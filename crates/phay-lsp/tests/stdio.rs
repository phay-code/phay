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
