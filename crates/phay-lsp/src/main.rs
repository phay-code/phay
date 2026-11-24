//! Phay's language server. LSP messages use standard input and output;
//! process errors go to standard error.

use std::error::Error;
use std::io;

use lsp_server::{Connection, ErrorCode, Message, Response};
use serde_json::json;

mod documents;
mod positions;

fn main() -> Result<(), Box<dyn Error>> {
    let (connection, io_threads) = Connection::stdio();
    serve(&connection)?;
    // Close the outgoing channel before joining the writer.
    drop(connection);
    io_threads.join()?;
    Ok(())
}

/// Runs one LSP session. Only `exit` after `shutdown` ends it successfully.
fn serve(connection: &Connection) -> Result<(), Box<dyn Error>> {
    let (id, _) = connection.initialize_start()?;
    connection.initialize_finish(
        id,
        json!({
            "capabilities": {
                "positionEncoding": "utf-16",
                "textDocumentSync": { "openClose": true, "change": 2 },
            },
            "serverInfo": {
                "name": "phay-lsp",
                "version": env!("CARGO_PKG_VERSION"),
            },
        }),
    )?;

    let mut documents = documents::DocumentSync::default();
    let mut shutting_down = false;
    for message in &connection.receiver {
        let response = match message {
            Message::Notification(notification) if notification.method == "exit" => {
                return if shutting_down {
                    Ok(())
                } else {
                    Err(io::Error::other("received exit before shutdown").into())
                };
            }
            Message::Request(request) if shutting_down => Response::new_err(
                request.id,
                ErrorCode::InvalidRequest as i32,
                "server has already shut down".into(),
            ),
            Message::Request(request) => match request.method.as_str() {
                "shutdown" if request.params.is_null() => {
                    shutting_down = true;
                    Response::new_ok(request.id, ())
                }
                "phay/compilerInfo" if request.params.is_null() => {
                    Response::new_ok(request.id, json!({ "version": phay_compiler::version() }))
                }
                "phay/syntaxTree" => documents.syntax_tree(request),
                "shutdown" | "phay/compilerInfo" => Response::new_err(
                    request.id,
                    ErrorCode::InvalidParams as i32,
                    format!("{} takes no parameters", request.method),
                ),
                "initialize" => Response::new_err(
                    request.id,
                    ErrorCode::InvalidRequest as i32,
                    "server has already initialized".into(),
                ),
                _ => Response::new_err(
                    request.id,
                    ErrorCode::MethodNotFound as i32,
                    format!("unsupported request: {}", request.method),
                ),
            },
            Message::Notification(notification) if !shutting_down => {
                let method = notification.method.as_str();
                match documents.handle(method, notification.params) {
                    Ok(Some(publication)) => connection.sender.send(publication.into())?,
                    Ok(None) => {}
                    Err(error) => eprintln!("phay-lsp: ignoring {method}: {error}"),
                }
                continue;
            }
            _ => continue,
        };
        connection.sender.send(response.into())?;
    }
    Err(io::Error::new(
        io::ErrorKind::UnexpectedEof,
        "client disconnected before exit",
    )
    .into())
}
