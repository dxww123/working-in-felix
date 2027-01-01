use super::*;

#[test]
fn empty_scope_is_single_line_json() {
    let (_, empty) = observe(Sampling::default(), || ());
    let mut bytes = vec![];
    empty.write_json(&mut bytes).unwrap();
    assert_eq!(String::from_utf8(bytes).unwrap(),"{\"sampling\":{\"every\":0,\"limit\":0,\"alternatives\":0},\"selections\":0,\"sampled\":0,\"truncated\":false,\"strategies\":[],\"probes\":[],\"rows\":[]}");
}
