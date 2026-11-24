use std::io::{BufReader, Read};
use std::process::{Child, ChildStdin, Command, ExitStatus, Stdio};
use std::sync::mpsc::{self, Receiver};
use std::thread;
use std::time::Duration;

use lsp_server::{ErrorCode, Message, Notification, Request, RequestId, Response};
use serde_json::{Value, json};

/// Drives the actual binary without an editor. Bound response waits so a
/// regression that stops answering cannot hang the test suite.
struct Server {
    child: Child,
    stdin: ChildStdin,
    messages: Receiver<std::io::Result<Message>>,
}

impl Server {
    fn spawn() -> Self {
        let mut child = Command::new(env!("CARGO_BIN_EXE_phay-lsp"))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let stdin = child.stdin.take().unwrap();
        let mut stdout = BufReader::new(child.stdout.take().unwrap());
        let (send, messages) = mpsc::channel();
        thread::spawn(move || {
            loop {
                match Message::read(&mut stdout) {
                    Ok(Some(message)) => {
                        if send.send(Ok(message)).is_err() {
                            break;
                        }
                    }
                    Ok(None) => break,
                    Err(error) => {
                        let _ = send.send(Err(error));
                        break;
                    }
                }
            }
        });
        Self {
            child,
            stdin,
            messages,
        }
    }

    fn request(&mut self, id: impl Into<RequestId>, method: &str, params: Value) -> Response {
        let id = id.into();
        Message::from(Request::new(id.clone(), method.into(), params))
            .write(&mut self.stdin)
            .unwrap();
        let message = self.receive(method);
        let Message::Response(response) = message else {
            panic!("expected response to {method}, got {message:?}");
        };
        assert_eq!(response.id, id);
        response
    }

    fn receive(&self, context: &str) -> Message {
        self.messages
            .recv_timeout(Duration::from_secs(5))
            .unwrap_or_else(|error| panic!("{context}: did not receive a message: {error}"))
            .unwrap()
    }

    fn published_diagnostics(&self) -> Value {
        let message = self.receive("publish diagnostics");
        let Message::Notification(notification) = message else {
            panic!("expected diagnostics, got {message:?}");
        };
        assert_eq!(notification.method, "textDocument/publishDiagnostics");
        notification.params
    }

    fn notify(&mut self, method: &str, params: Value) {
        Message::from(Notification::new(method.into(), params))
            .write(&mut self.stdin)
            .unwrap();
    }

    fn open_document(&mut self, uri: &str, version: i32, text: &str) {
        self.notify(
            "textDocument/didOpen",
            json!({ "textDocument": { "uri": uri, "languageId": "phay", "version": version, "text": text } }),
        );
        assert_eq!(self.published_diagnostics()["version"], version);
    }

    fn syntax_tree(&mut self, id: i32, uri: &str) -> Response {
        self.request(
            id,
            "phay/syntaxTree",
            json!({ "textDocument": { "uri": uri } }),
        )
    }

    fn initialize(&mut self) -> Value {
        let result = self
            .request(
                1,
                "initialize",
                json!({ "processId": null, "capabilities": {} }),
            )
            .response_result
            .unwrap();
        self.notify("initialized", json!({}));
        result
    }

    fn exit(&mut self) -> ExitStatus {
        self.notify("exit", Value::Null);
        // Keep stdin open to verify that `exit`, not EOF, stops the server.
        assert!(matches!(
            self.messages.recv_timeout(Duration::from_secs(5)),
            Err(mpsc::RecvTimeoutError::Disconnected)
        ));
        self.child.wait().unwrap()
    }
}

impl Drop for Server {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

#[test]
fn compiler_info_round_trips_over_stdio() {
    let mut server = Server::spawn();
    let initialized = server.initialize();
    assert_eq!(
        initialized["capabilities"],
        json!({
            "positionEncoding": "utf-16",
            "textDocumentSync": { "openClose": true, "change": 2 },
        })
    );
    assert_eq!(initialized["serverInfo"]["name"], "phay-lsp");

    let response = server.request("compiler-info".to_owned(), "phay/compilerInfo", Value::Null);
    assert_eq!(
        response.response_result.unwrap(),
        json!({ "version": phay_compiler::version() })
    );
    let shutdown = server.request(2, "shutdown", Value::Null);
    assert_eq!(shutdown.response_result.unwrap(), Value::Null);
    assert!(server.exit().success());
}

#[test]
fn publishes_versioned_utf16_diagnostics_and_clears_them_over_stdio() {
    let mut server = Server::spawn();
    server.initialize();
    let uri = "untitled:Phay-1";
    server.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": uri, "languageId": "phay", "version": 1, "text": "// header\r\n\"😀\"; @" } }),
    );
    let published = server.published_diagnostics();
    assert_eq!(published["uri"], uri);
    assert_eq!(published["version"], 1);
    let diagnostics = published["diagnostics"].as_array().unwrap();
    let lexical = diagnostics
        .iter()
        .find(|error| error["message"].as_str().unwrap().contains("unrecognized"))
        .expect("compiler's unrecognized character diagnostic");
    assert_eq!(lexical["source"], "phay");
    assert_eq!(lexical["severity"], 1);
    assert_eq!(
        lexical["range"],
        json!({ "start": { "line": 1, "character": 6 }, "end": { "line": 1, "character": 7 } })
    );

    // A stale edit must not publish or change the baseline of the next edit.
    server.notify(
        "textDocument/didChange",
        json!({
            "textDocument": { "uri": uri, "version": 1 },
            "contentChanges": [{ "text": "stale" }]
        }),
    );
    server.notify(
        "textDocument/didChange",
        json!({
            "textDocument": { "uri": uri, "version": 2 },
            "contentChanges": [{
                "range": { "start": { "line": 1, "character": 6 }, "end": { "line": 1, "character": 7 } },
                "text": ""
            }]
        }),
    );
    assert_eq!(
        server.published_diagnostics(),
        json!({ "uri": uri, "version": 2, "diagnostics": [] })
    );

    server.notify(
        "textDocument/didChange",
        json!({
            "textDocument": { "uri": uri, "version": 3 },
            "contentChanges": [{ "text": "let x =" }]
        }),
    );
    let published = server.published_diagnostics();
    assert_eq!(published["uri"], uri);
    assert_eq!(published["version"], 3);
    assert_eq!(
        published["diagnostics"],
        json!([{
            "range": { "start": { "line": 0, "character": 7 }, "end": { "line": 0, "character": 7 } },
            "source": "phay",
            "severity": 1,
            "message": "expected expression",
        }])
    );
    // A newer batch with an invalid range must not publish either.
    server.notify(
        "textDocument/didChange",
        json!({
            "textDocument": { "uri": uri, "version": 4 },
            "contentChanges": [{
                "range": { "start": { "line": 1, "character": 0 }, "end": { "line": 1, "character": 0 } },
                "text": "invalid"
            }]
        }),
    );
    server.notify(
        "textDocument/didClose",
        json!({ "textDocument": { "uri": uri } }),
    );
    assert_eq!(
        server.published_diagnostics(),
        json!({ "uri": uri, "diagnostics": [] })
    );
    // An edit after close is rejected without ending the session.
    server.notify(
        "textDocument/didChange",
        json!({
            "textDocument": { "uri": uri, "version": 5 },
            "contentChanges": [{ "text": "closed" }]
        }),
    );
    let response = server.request(2, "phay/compilerInfo", Value::Null);
    assert_eq!(
        response.response_result.unwrap(),
        json!({ "version": phay_compiler::version() })
    );
    server
        .request(3, "shutdown", Value::Null)
        .response_result
        .unwrap();
    assert!(server.exit().success());

    let mut stderr = String::new();
    server
        .child
        .stderr
        .take()
        .unwrap()
        .read_to_string(&mut stderr)
        .unwrap();
    assert_eq!(
        stderr.lines().collect::<Vec<_>>(),
        [
            "phay-lsp: ignoring textDocument/didChange: document version did not increase",
            "phay-lsp: ignoring textDocument/didChange: line out of bounds",
            "phay-lsp: ignoring textDocument/didChange: document is not open",
        ]
    );
}

#[test]
fn syntax_tree_contains_lossless_entries_for_the_current_unsaved_version() {
    let mut server = Server::spawn();
    server.initialize();
    let uri = "untitled:Phay-tree";
    let text = "// header\r\nlet x = (\"😀\");\r\n";
    server.open_document(uri, 10, text);

    let tree = server.syntax_tree(2, uri).response_result.unwrap();
    assert_eq!(tree["uri"], uri);
    assert_eq!(tree["version"], 10);
    assert_eq!(reconstruct_syntax_tree(&tree), text);
    let entries = tree["entries"].as_array().unwrap();
    let root_id = tree["root"].as_u64().unwrap() as usize;
    assert_eq!(
        entries[root_id]["range"],
        json!({ "start": { "line": 0, "character": 0 }, "end": { "line": 2, "character": 0 } })
    );
    let string = entries
        .iter()
        .find(|entry| entry["kind"] == "StringLiteral")
        .unwrap();
    assert_eq!(string["text"], "\"😀\"");
    assert_eq!(
        string["range"],
        json!({ "start": { "line": 1, "character": 9 }, "end": { "line": 1, "character": 13 } })
    );
    assert!(
        entries
            .iter()
            .any(|entry| entry["kind"] == "Trivia" && entry["text"] == "// header")
    );
    let group = entries
        .iter()
        .find(|entry| entry["kind"] == "Group(Parenthesis)")
        .unwrap();
    let closer_id = group["delimiters"]["closing"].as_u64().unwrap() as usize;
    assert_eq!(entries[closer_id]["text"], ")");
    assert_eq!(
        group["children"].as_array().unwrap().last().unwrap(),
        &group["delimiters"]["closing"]
    );

    let addition = "let y = (1, @";
    server.notify(
        "textDocument/didChange",
        json!({
            "textDocument": { "uri": uri, "version": 11 },
            "contentChanges": [{
                "range": { "start": { "line": 2, "character": 0 }, "end": { "line": 2, "character": 0 } },
                "text": addition
            }]
        }),
    );
    assert!(
        !server.published_diagnostics()["diagnostics"]
            .as_array()
            .unwrap()
            .is_empty()
    );
    let tree = server.syntax_tree(3, uri).response_result.unwrap();
    assert_eq!(tree["version"], 11);
    assert_eq!(reconstruct_syntax_tree(&tree), format!("{text}{addition}"));
    let entries = tree["entries"].as_array().unwrap();
    let group = entries
        .iter()
        .find(|entry| entry["kind"] == "Group(Parenthesis)" && entry["range"]["start"]["line"] == 2)
        .unwrap();
    assert_eq!(group["delimiters"]["opening"], group["children"][0]);
    assert_eq!(group["delimiters"].get("closing"), Some(&Value::Null));
    assert!(
        entries
            .iter()
            .any(|entry| entry["kind"] == "Invalid" && entry["text"] == "@")
    );
    server
        .request(4, "shutdown", Value::Null)
        .response_result
        .unwrap();
    assert!(server.exit().success());
}

/// Follow child indices (not array order) and require every entry to appear once.
fn reconstruct_syntax_tree(tree: &Value) -> String {
    let index = |id: &Value| id.as_u64().unwrap() as usize;
    let entries = tree["entries"].as_array().unwrap();
    let root = index(&tree["root"]);
    assert_eq!(entries[root]["kind"], "Root");
    let mut pending = vec![root];
    let mut seen = vec![false; entries.len()];
    let mut text = String::new();
    while let Some(id) = pending.pop() {
        assert!(!seen[id], "entry {id} is reachable more than once");
        seen[id] = true;
        let entry = &entries[id];
        match entry["entryType"].as_str().unwrap() {
            "node" => pending.extend(
                entry["children"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .rev()
                    .map(index),
            ),
            "token" => text.push_str(entry["text"].as_str().unwrap()),
            other => panic!("unknown entry type {other}"),
        }
    }
    assert!(seen.into_iter().all(|seen| seen));
    text
}

#[test]
fn deeply_nested_syntax_tree_round_trips_over_stdio() {
    let mut server = Server::spawn();
    server.initialize();
    let uri = "untitled:Phay-deep-tree";
    // Exceed both the parser's expression nesting limit and serde_json's
    // default decoding depth. Grouping retains the inner delimiters.
    let text = format!("{}0{}", "(".repeat(160), ")".repeat(160));
    server.open_document(uri, 1, &text);
    let tree = server.syntax_tree(2, uri).response_result.unwrap();
    assert_eq!(reconstruct_syntax_tree(&tree), text);
    server
        .request(3, "shutdown", Value::Null)
        .response_result
        .unwrap();
    assert!(server.exit().success());
}

#[test]
fn syntax_tree_requires_an_open_synchronized_document() {
    let mut server = Server::spawn();
    server.initialize();
    let uri = "file:///not-read-from-disk.phay";
    let request_failed = ErrorCode::RequestFailed as i32;

    let invalid = server.request(2, "phay/syntaxTree", json!({ "textDocument": {} }));
    assert_eq!(
        invalid.response_result.unwrap_err().code,
        ErrorCode::InvalidParams as i32,
    );
    let unopened = server.syntax_tree(3, uri).response_result.unwrap_err();
    assert_eq!(unopened.code, request_failed);
    assert_eq!(unopened.message, "document is not open");

    server.open_document(uri, 1, "let x = 1");
    server.notify(
        "textDocument/didChange",
        json!({ "textDocument": { "uri": uri, "version": 2 }, "contentChanges": [{ "text": 42 }] }),
    );
    let unsynchronized = server.syntax_tree(4, uri).response_result.unwrap_err();
    assert_eq!(unsynchronized.code, request_failed);
    assert!(unsynchronized.message.contains("out of sync"));

    server.notify(
        "textDocument/didChange",
        json!({ "textDocument": { "uri": uri, "version": 3 }, "contentChanges": [{ "text": "" }] }),
    );
    server.published_diagnostics();
    let empty = server.syntax_tree(5, uri).response_result.unwrap();
    assert_eq!(empty["version"], 3);
    assert_eq!(empty["entries"].as_array().unwrap().len(), 1);
    assert_eq!(reconstruct_syntax_tree(&empty), "");

    server.notify(
        "textDocument/didClose",
        json!({ "textDocument": { "uri": uri } }),
    );
    server.published_diagnostics();
    let closed = server.syntax_tree(6, uri).response_result.unwrap_err();
    assert_eq!(closed.code, request_failed);
    assert_eq!(closed.message, "document is not open");
    server
        .request(7, "shutdown", Value::Null)
        .response_result
        .unwrap();
    assert!(server.exit().success());
}

#[test]
fn requests_respect_lifecycle_and_method_contracts() {
    let mut server = Server::spawn();
    let early = server.request(0, "phay/compilerInfo", Value::Null);
    assert_eq!(
        early.response_result.unwrap_err().code,
        ErrorCode::ServerNotInitialized as i32
    );
    server.initialize();
    for (id, method, params, expected) in [
        (
            2,
            "textDocument/hover",
            json!({}),
            ErrorCode::MethodNotFound,
        ),
        (3, "phay/compilerInfo", json!([]), ErrorCode::InvalidParams),
        (4, "initialize", json!({}), ErrorCode::InvalidRequest),
        (5, "shutdown", json!([]), ErrorCode::InvalidParams),
    ] {
        let response = server.request(id, method, params);
        assert_eq!(response.response_result.unwrap_err().code, expected as i32);
    }
    server
        .request(6, "shutdown", Value::Null)
        .response_result
        .unwrap();
    let late = server.request(7, "phay/compilerInfo", Value::Null);
    assert_eq!(
        late.response_result.unwrap_err().code,
        ErrorCode::InvalidRequest as i32
    );
    assert!(server.exit().success());
}

#[test]
fn exit_without_shutdown_fails() {
    let mut server = Server::spawn();
    server.initialize();
    assert_eq!(server.exit().code(), Some(1));
}
