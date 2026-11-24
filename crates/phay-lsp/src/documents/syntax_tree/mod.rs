//! Serializes an open document's current CST without expanding nested JSON.

use lsp_server::{ErrorCode, Request, Response};
use phay_compiler::SourceKey;
use phay_syntax::Cst;
use phay_syntax::token::{NumericLiteral, Token};
use serde::Serialize;

use super::{DocumentIdentifier, DocumentParams, DocumentSync};
use crate::positions::{TextRange, byte_positions};

impl DocumentSync {
    /// Returns the current tree only when the recorded editor version and CST agree.
    pub(crate) fn syntax_tree(&self, request: Request) -> Response {
        let params: DocumentParams<DocumentIdentifier> =
            match serde_json::from_value(request.params) {
                Ok(params) => params,
                Err(error) => {
                    return Response::new_err(
                        request.id,
                        ErrorCode::InvalidParams as i32,
                        error.to_string(),
                    );
                }
            };
        let uri = params.text_document.uri;
        let key = SourceKey::new(uri.as_str());
        let Some(state) = self.open.get(&key) else {
            return Response::new_err(
                request.id,
                ErrorCode::RequestFailed as i32,
                "document is not open".into(),
            );
        };
        if !state.synchronized {
            return Response::new_err(
                request.id,
                ErrorCode::RequestFailed as i32,
                "document is out of sync; send a full-text replacement or reopen it".into(),
            );
        }

        let source = self
            .compiler
            .source(&key)
            .expect("open document has a source");
        Response::new_ok(
            request.id,
            SyntaxTree::new(uri, state.version, source.cst()),
        )
    }
}

/// Entry IDs are indices into this response, not stable identities across edits.
#[derive(Serialize)]
struct SyntaxTree<'a> {
    uri: String,
    version: i32,
    root: usize,
    entries: Vec<Entry<'a>>,
}

impl<'a> SyntaxTree<'a> {
    fn new(uri: String, version: i32, cst: &'a Cst) -> Self {
        let source = cst.source();
        // The span table has an entry for each node and token, and nothing else.
        let ids = (0..source.span_count()).map(|index| source.id(index).unwrap());
        let positions = byte_positions(
            source.text(),
            ids.clone().flat_map(|id| {
                let span = source.span(id).unwrap();
                [span.start, span.end]
            }),
        );
        let entries = ids
            .zip(positions.as_chunks::<2>().0)
            .map(|(id, &[start, end])| {
                let (kind, data) = if let Some(node) = cst.node(id) {
                    (
                        format!("{:?}", node.kind()),
                        EntryData::Node {
                            children: node.children().iter().map(|child| child.index()).collect(),
                            delimiters: node.opening_delimiter().map(|opening| Delimiters {
                                opening: opening.index(),
                                closing: node.closing_delimiter().map(|closing| closing.index()),
                            }),
                        },
                    )
                } else {
                    (
                        token_kind(cst.token(id).expect("CST span belongs to a node or token")),
                        EntryData::Token {
                            text: source.slice(id).unwrap(),
                        },
                    )
                };
                Entry {
                    kind,
                    range: TextRange { start, end },
                    data,
                }
            })
            .collect();
        Self {
            uri,
            version,
            root: cst.root().index(),
            entries,
        }
    }
}

#[derive(Serialize)]
struct Entry<'a> {
    kind: String,
    range: TextRange,
    #[serde(flatten)]
    data: EntryData<'a>,
}

#[derive(Serialize)]
#[serde(tag = "entryType", rename_all = "camelCase")]
enum EntryData<'a> {
    Node {
        children: Vec<usize>,
        #[serde(skip_serializing_if = "Option::is_none")]
        delimiters: Option<Delimiters>,
    },
    Token {
        text: &'a str,
    },
}

#[derive(Serialize)]
struct Delimiters {
    opening: usize,
    closing: Option<usize>,
}

/// Labels are for display. Token text travels separately in its original spelling.
fn token_kind(token: &Token) -> String {
    match token {
        Token::Identifier(_) => "Identifier",
        Token::StringLiteral(_) => "StringLiteral",
        Token::NumericLiteral(NumericLiteral::Integer(_)) => "Integer",
        Token::NumericLiteral(NumericLiteral::Decimal(_)) => "Decimal",
        Token::Trivia(_) => "Trivia",
        Token::Invalid(_) => "Invalid",
        fixed => return format!("{fixed:?}"),
    }
    .into()
}
