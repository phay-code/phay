use super::*;

#[test]
fn converts_out_of_order_offsets_across_unicode_and_line_endings() {
    let text = "é😀\r\nx\ry\n";
    // Include both CRLF boundaries, EOF after a newline, and a repeated endpoint.
    let offsets = [12, 7, 0, 8, 2, 11, 6, 10, 9, 8];
    let positions = byte_positions(text, offsets.into_iter());
    assert_eq!(
        positions
            .iter()
            .map(|position| (position.line, position.character))
            .collect::<Vec<_>>(),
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

    for (position, offset) in positions.into_iter().zip(offsets) {
        // The interior of CRLF maps to the same position as its start.
        let expected = if offset == 7 { 6 } else { offset };
        assert_eq!(position.byte_offset(text), Ok(expected));
    }
}
