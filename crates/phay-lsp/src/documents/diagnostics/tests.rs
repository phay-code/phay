use super::*;

#[test]
fn converts_out_of_order_offsets_across_unicode_and_line_endings() {
    let text = "é😀\r\nx\ry\n";
    // Include both CRLF boundaries, EOF after a newline, and a repeated endpoint.
    let offsets = [12, 7, 0, 8, 2, 11, 6, 10, 9, 8];
    let positions = byte_positions(text, offsets.into_iter())
        .into_iter()
        .map(|position| (position.line, position.character))
        .collect::<Vec<_>>();
    assert_eq!(
        positions,
        [
            (3, 0),
            (0, 3),
            (0, 0),
            (1, 0),
            (0, 1),
            (2, 1),
            (0, 3),
            (2, 0),
            (1, 1),
            (1, 0),
        ]
    );
}
