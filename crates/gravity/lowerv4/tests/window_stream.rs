//! A window over a window by one PARTITION BY streams its second sort (ops/sort/inc_stream.rs `Pull::Window`): the
//! producer of the Incremental Sort is a pulled set, where a full sort would hold every row beside the first one's run.
//! Fixture tests/window/stream.plan (its statement in it): `row_number()` by a column down, then up.
use gravity_lowerv4_it as common;
use gravity_program::protos::ProtoKind;

/// The Cte proto's `arg` bit of a streamed sort's producer (inc_stream.rs `SORT_STREAM`).
const SORT_STREAM: u64 = 1 << 36;

fn streams(text: &str) -> usize {
    let l = common::lower_fixture(text).expect("the fixture decomposes").unwrap_or_else(|e| panic!("refused: {e:?}"));
    l.descs.v4.protos.iter().filter(|p| p.kind == ProtoKind::Cte && p.arg & SORT_STREAM != 0).count()
}

#[test]
fn a_window_over_a_window_streams_its_second_sort() {
    let p = common::manifest_dir().join("tests/window/stream.plan");
    let text = std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
    assert_eq!(streams(&text), 1);
    // rank() keeps its partition's rows: as the reader's window, then as the producer's
    let (row_number, rank) = (":winfnoid 3100", ":winfnoid 3101");
    let (head, tail) = text.rsplit_once(row_number).expect("two windows");
    assert_eq!(streams(&text.replacen(row_number, rank, 1)), 0, "the reader keeps a partition");
    assert_eq!(streams(&format!("{head}{rank}{tail}")), 0, "the producer keeps a partition");
}

fn streams_in(name: &str) -> usize {
    let p = common::manifest_dir().join("tests/window").join(name);
    streams(&std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display())))
}

/// The reader ends in a third sort, whose run took the number of the first one's while the stream still read it; an
/// Append's arms fill the first one's run together.
#[test]
fn a_streamed_sort_whose_reader_sorts_keeps_its_producers_run() {
    assert_eq!((streams_in("stream-sort.plan"), streams_in("stream-union.plan")), (1, 1));
}

/// What a stream reads runs ahead of it: never for an InitPlan, which the statement may not read.
#[test]
fn a_window_over_a_window_in_an_initplan_keeps_its_sort() {
    assert_eq!(streams_in("stream-init.plan"), 0);
}
