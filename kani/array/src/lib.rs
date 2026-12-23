//! Kani checks of the four `Array` functions of `zcash_encoding` 0.5.1.
//!
//! Each kind of check asks of the Rust what Lean proves:
//!
//! 1. Items of a fixed number of bytes: the bytes read are the right bytes, in the right items.
//!    `decode?_bytes_eq_some_iff` and `length_encode_bytes` of `Zcash.Encoding.Array`, at a few
//!    sizes.
//! 2. An item function left open: `Array` calls it in order, stops at the first call that
//!    fails, and gives back that call's error. `read_eq_error` and `write_eq_error` of
//!    `Zcash.Encoding.Array.Model` prove this of the transcription.
//! 3. A reader and writer that must not be used: `Array` itself never reads or writes. In the
//!    transcription only the item function has the reader or the writer.
//!
//! To review: the six checks and the first table. In the second table each control is a check
//! on a reader or writer that is `Array`'s with one thing wrong, and names the claim it must
//! fail on. Every claim the six checks make of `Array` is named by at least one control, which
//! `run.sh` checks. The two assertions that begin "the table gives" are about the table.
#![cfg(kani)]

use core::cell::{Cell, RefCell};
use core::sync::atomic::{AtomicU32, Ordering};
use corez::io::{self, Read, Write};
use zcash_encoding::Array;

/// One of the three readers, or in the controls a reader that is wrong in one way. Every
/// check reads into a `Vec`, with an item reader that is an `Fn`.
trait ArrayReader {
    fn read<R: Read, E, F>(reader: R, count: usize, func: F) -> io::Result<Vec<E>>
    where
        F: Fn(&mut R) -> io::Result<E>;
}

/// `Array::write`, or in the controls a writer that is wrong in one way.
trait ArrayWriter {
    fn write<W: Write, E, I: IntoIterator<Item = E>, F>(writer: W, items: I, func: F) -> io::Result<()>
    where
        F: Fn(&mut W, &E) -> io::Result<()>;
}

struct ReadFn;
struct ReadCollected;
struct ReadCollectedMut;
struct WriteFn;

impl ArrayReader for ReadFn {
    fn read<R: Read, E, F>(reader: R, count: usize, func: F) -> io::Result<Vec<E>>
    where
        F: Fn(&mut R) -> io::Result<E>,
    {
        Array::read(reader, count, func)
    }
}

impl ArrayReader for ReadCollected {
    fn read<R: Read, E, F>(reader: R, count: usize, func: F) -> io::Result<Vec<E>>
    where
        F: Fn(&mut R) -> io::Result<E>,
    {
        Array::read_collected(reader, count, func)
    }
}

impl ArrayReader for ReadCollectedMut {
    fn read<R: Read, E, F>(reader: R, count: usize, func: F) -> io::Result<Vec<E>>
    where
        F: Fn(&mut R) -> io::Result<E>,
    {
        Array::read_collected_mut(reader, count, func)
    }
}

impl ArrayWriter for WriteFn {
    fn write<W: Write, E, I: IntoIterator<Item = E>, F>(writer: W, items: I, func: F) -> io::Result<()>
    where
        F: Fn(&mut W, &E) -> io::Result<()>,
    {
        Array::write(writer, items, func)
    }
}

// 1. Items of a fixed number of bytes.

/// Reads an item of `K` bytes: the next `K` bytes, or an error if fewer are left.
fn next_bytes<const K: usize, R: Read>(r: &mut R) -> io::Result<[u8; K]> {
    let mut item = [0u8; K];
    r.read_exact(&mut item)?;
    Ok(item)
}

/// For any count and any input of up to `N` bytes, with items of `K` bytes: the read succeeds
/// exactly when the input holds `count` items. It then gives those items in order and leaves
/// the bytes after them.
fn reads_the_items<A: ArrayReader, const K: usize, const N: usize>() {
    let buf: [u8; N] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= N);
    let count: usize = kani::any();
    let input = &buf[..len];
    let mut rest = input;
    let result = A::read(&mut rest, count, next_bytes::<K, _>);
    // Whether the input holds `count` items. A division, since `K * count` can overflow.
    let fits = count <= len / K;
    match result {
        Ok(items) => {
            assert!(fits, "an accepted input holds count items");
            assert!(items.len() == count, "exactly count items are given");
            let mut i = 0;
            while i < count {
                assert!(
                    items[i][..] == input[K * i..K * i + K],
                    "item i is the i-th run of K bytes"
                );
                i += 1;
            }
            assert!(rest == &input[K * count..], "the bytes after the items are left");
        }
        Err(_) => assert!(!fits, "a rejected input does not hold count items"),
    }
}

/// For any list of up to `L` items of `K` bytes, into a buffer with room for exactly `L` of
/// them: the list is written, as its items one after another.
fn writes_the_items<A: ArrayWriter, const K: usize, const L: usize, const B: usize>() {
    assert!(B == K * L, "the table gives B as K * L");
    let items: [[u8; K]; L] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= L);
    let mut out = [0u8; B];
    let mut room = &mut out[..];
    let result = A::write(&mut room, items[..len].iter(), |w, item| w.write_all(&item[..]));
    let written = B - room.len();
    assert!(result.is_ok(), "the list is written");
    assert!(written == K * len, "K bytes are written for each item");
    let mut i = 0;
    while i < len {
        assert!(out[K * i..K * i + K] == items[i][..], "the i-th run of K bytes is item i");
        i += 1;
    }
}

// 2. An item function left open.

/// Any of seven kinds of error, chosen by Kani: all that `corez::io` has without `std`. With
/// `std` there are more, and these seven are among them. `Interrupted` is one: `read_exact`
/// and `write_all` try again after it, and `Array` must not.
fn any_kind() -> io::ErrorKind {
    let k: u8 = kani::any();
    kani::assume(k < 7);
    match k {
        0 => io::ErrorKind::NotFound,
        1 => io::ErrorKind::InvalidData,
        2 => io::ErrorKind::InvalidInput,
        3 => io::ErrorKind::WriteZero,
        4 => io::ErrorKind::UnexpectedEof,
        5 => io::ErrorKind::Interrupted,
        _ => io::ErrorKind::Other,
    }
}

/// What an error from the item function carries: a number. Asking the error for its source
/// reaches `Tag::source`, which writes the number to `TAG_SEEN`. The two builds have no other
/// way in common to read what an error carries, short of formatting it.
#[derive(Debug)]
struct Tag(u16);

/// The tag last seen, or `NO_TAG`, which no tag is: a tag is a `u16`.
static TAG_SEEN: AtomicU32 = AtomicU32::new(NO_TAG);
const NO_TAG: u32 = u32::MAX;

impl core::fmt::Display for Tag {
    fn fmt(&self, _f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        Ok(())
    }
}

impl core::error::Error for Tag {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        TAG_SEEN.store(u32::from(self.0), Ordering::Relaxed);
        None
    }
}

/// The tag `e` carries, if it carries one.
fn tag_of(e: &io::Error) -> Option<u16> {
    TAG_SEEN.store(NO_TAG, Ordering::Relaxed);
    let _ = core::error::Error::source(e);
    u16::try_from(TAG_SEEN.load(Ordering::Relaxed)).ok()
}

/// The error of a failed call: of the kind given, carrying `tag` when `TAGGED`.
fn error<const TAGGED: bool>(kind: io::ErrorKind, tag: u16) -> io::Error {
    if TAGGED { io::Error::new(kind, Tag(tag)) } else { io::Error::from(kind) }
}

/// What the calls of the item function did, in order.
struct Record<const S: usize> {
    calls: usize,
    /// Whether call `i` succeeded.
    ok: [bool; S],
    /// The kind of error call `i` failed with.
    kind: [io::ErrorKind; S],
    /// The number of bytes (or of bytes of room) there were when call `i` began.
    before: [usize; S],
    /// The number of bytes (or of bytes of room) left after call `i`.
    left: [usize; S],
    /// The item call `i` returned or was given; a failed call's error carries it as its tag.
    item: [u16; S],
}

impl<const S: usize> Record<S> {
    fn new() -> Self {
        Record {
            calls: 0,
            ok: [false; S],
            kind: [io::ErrorKind::Other; S],
            before: [0; S],
            left: [0; S],
            item: [0; S],
        }
    }
}

/// For any count, any input of up to `N` bytes, and any item reader: one that on each call
/// takes any number of the bytes left and then succeeds with any item or fails with any kind
/// of error, and that may do differently on every call. The read calls it at most `count`
/// times, each call starting where the one before left, and makes no call after one that
/// failed. The bytes left are those the last call left. If no call failed, `count` calls were
/// made and the read gives what they returned, in order. If one did, the read fails with an
/// error of the kind that call gave, and where `TAGGED`, carrying what that call's error
/// carried.
///
/// The items are of 2 bytes, so that the `Vec` returned has room for four at first. The input
/// is zeros: the item reader does not look at the bytes, and `Array` can see them only by
/// reading, which moves the position the check follows. `S - 1` calls may succeed and the
/// call after them fails, so the count can be any `usize`. The record is changed through a
/// `RefCell`, since the item reader is an `Fn`.
fn reads_in_order_and_stops<A: ArrayReader, const N: usize, const S: usize, const TAGGED: bool>() {
    let buf = [0u8; N];
    let len: usize = kani::any();
    kani::assume(len <= N);
    let count: usize = kani::any();
    let cell = RefCell::new(Record::<S>::new());
    let mut rest = &buf[..len];
    let result = A::read(&mut rest, count, |r: &mut &mut &[u8]| {
        let mut rec = cell.borrow_mut();
        let i = rec.calls;
        rec.before[i] = r.len();
        let take: usize = kani::any();
        kani::assume(take <= r.len());
        **r = &r[take..];
        let item: u16 = kani::any();
        let ok: bool = kani::any();
        kani::assume(i + 1 < S || !ok);
        let kind = any_kind();
        rec.ok[i] = ok;
        rec.kind[i] = kind;
        rec.left[i] = r.len();
        rec.item[i] = item;
        rec.calls = i + 1;
        if ok { Ok(item) } else { Err(error::<TAGGED>(kind, item)) }
    });
    let left = rest.len();
    let rec = cell.into_inner();
    let calls = rec.calls;
    assert!(calls <= count, "at most count calls are made");
    let mut i = 0;
    while i < calls {
        let start = if i == 0 { len } else { rec.left[i - 1] };
        assert!(rec.before[i] == start, "each call starts where the one before left");
        assert!(i + 1 == calls || rec.ok[i], "no call is made after a call that failed");
        i += 1;
    }
    let end = if calls == 0 { len } else { rec.left[calls - 1] };
    assert!(left == end, "the bytes left are those the last call left");
    match result {
        Ok(items) => {
            assert!(calls == count, "on success count calls were made");
            assert!(calls == 0 || rec.ok[calls - 1], "on success the last call succeeded");
            assert!(items.len() == count, "on success count items are given");
            let mut i = 0;
            while i < count {
                assert!(items[i] == rec.item[i], "item i is what call i returned");
                i += 1;
            }
        }
        Err(e) => {
            assert!(calls >= 1 && !rec.ok[calls - 1], "on failure the last call failed");
            assert!(e.kind() == rec.kind[calls - 1], "the error has the kind the failing call gave");
            if TAGGED {
                assert!(
                    tag_of(&e) == Some(rec.item[calls - 1]),
                    "the error carries what the failing call's error carried"
                );
            }
        }
    }
}

/// For any list of up to `L` items and any item writer: one that on each call writes its
/// item's low byte 0, 1 or 2 times and then succeeds or fails with any kind of error. The
/// write calls it at most once for each item, call `i` with item `i`, each call starting with
/// the room the one before left, and makes no call after one that failed. The room left is
/// what the last call left. If no call failed, one call was made for each item and the write
/// succeeds. If one did, the write fails with an error of the kind that call gave, and where
/// `TAGGED`, carrying what that call's error carried.
///
/// A writer is written to only by moving on through it, so the room at each call fixes the
/// bytes written as those the calls wrote. The buffer has room for every call to write twice.
fn writes_in_order_and_stops<A: ArrayWriter, const L: usize, const S: usize, const B: usize, const TAGGED: bool>() {
    assert!(S == L + 1 && B == 2 * L, "the table gives S as L + 1 and B as 2 * L");
    let items: [u16; L] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= L);
    let cell = RefCell::new(Record::<S>::new());
    let mut out = [0u8; B];
    let mut room = &mut out[..];
    let result = A::write(&mut room, items[..len].iter(), |w, item| {
        let mut rec = cell.borrow_mut();
        let i = rec.calls;
        rec.before[i] = w.len();
        let times: usize = kani::any();
        kani::assume(times <= 2 && times <= w.len());
        let written = w.write_all(&[**item as u8; 2][..times]);
        let ok = written.is_ok() && kani::any();
        let kind = any_kind();
        rec.ok[i] = ok;
        rec.kind[i] = kind;
        rec.left[i] = w.len();
        rec.item[i] = **item;
        rec.calls = i + 1;
        if ok { Ok(()) } else { Err(error::<TAGGED>(kind, **item)) }
    });
    let left = room.len();
    let rec = cell.into_inner();
    let calls = rec.calls;
    assert!(calls <= len, "at most one call is made for each item");
    let mut i = 0;
    while i < calls {
        let start = if i == 0 { B } else { rec.left[i - 1] };
        assert!(rec.before[i] == start, "each call starts with the room the one before left");
        assert!(rec.item[i] == items[i], "call i is given item i");
        assert!(i + 1 == calls || rec.ok[i], "no call is made after a call that failed");
        i += 1;
    }
    let end = if calls == 0 { B } else { rec.left[calls - 1] };
    assert!(left == end, "the room left is what the last call left");
    match result {
        Ok(()) => {
            assert!(calls == len, "on success one call was made for each item");
            assert!(calls == 0 || rec.ok[calls - 1], "on success the last call succeeded");
        }
        Err(e) => {
            assert!(calls >= 1 && !rec.ok[calls - 1], "on failure the last call failed");
            assert!(e.kind() == rec.kind[calls - 1], "the error has the kind the failing call gave");
            if TAGGED {
                assert!(
                    tag_of(&e) == Some(rec.item[calls - 1]),
                    "the error carries what the failing call's error carried"
                );
            }
        }
    }
}

// 3. A reader and writer that must not be used.

/// A reader and writer that panics when used. Kani reports a panic that can be reached.
struct Trap;

impl Read for Trap {
    fn read(&mut self, _buf: &mut [u8]) -> io::Result<usize> {
        panic!("the reader was read from")
    }
}

impl Write for Trap {
    fn write(&mut self, _buf: &[u8]) -> io::Result<usize> {
        panic!("the writer was written to")
    }
    fn flush(&mut self) -> io::Result<()> {
        panic!("the writer was flushed")
    }
}

/// The outcome of a call of an item function that touches nothing: it succeeds or fails, as
/// Kani chooses, and after `m` successes it fails.
fn any_outcome(calls: &Cell<usize>, m: usize) -> io::Result<u16> {
    let i = calls.get();
    calls.set(i + 1);
    let ok: bool = kani::any();
    kani::assume(i < m || !ok);
    if ok { Ok(kani::any()) } else { Err(io::Error::from(any_kind())) }
}

/// For any count, with an item reader that does not use the reader and of which up to `M`
/// calls succeed: the read never reads from the reader itself. `Trap` panics if it does. If
/// the read succeeds, `count` calls were made.
fn never_touches_the_reader<A: ArrayReader, const M: usize>() {
    let count: usize = kani::any();
    let calls = Cell::new(0);
    let result = A::read(Trap, count, |_r: &mut Trap| any_outcome(&calls, M));
    assert!(result.is_err() || calls.get() == count, "a read that succeeds made count calls");
}

/// For any list of up to `L` items, with an item writer that does not use the writer: the
/// write never writes to the writer itself, and never flushes it. `Trap` panics if it does.
/// If the write succeeds, one call was made for each item.
fn never_touches_the_writer<A: ArrayWriter, const L: usize>() {
    let items: [u16; L] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= L);
    let calls = Cell::new(0);
    let result = A::write(Trap, items[..len].iter(), |_w: &mut Trap, _item| {
        any_outcome(&calls, L).map(|_| ())
    });
    assert!(result.is_err() || calls.get() == len, "a write that succeeds made one call for each item");
}

// `unwind` bounds every loop but one. Where a check compares two runs of bytes, CBMC takes
// one turn of a loop of its own for each byte; `run.sh` bounds that loop by `compare`, the
// longest run compared plus one. A control also names, after `fails`, the claim it must fail
// on; `run.sh` checks that it failed on that claim and on nothing but claims of this file.
macro_rules! checks {
    ($($name:ident = (unwind $unwind:literal $(, compare $compare:literal)? $(, fails $fails:literal)?)
        $check:ident::<$($arg:tt),*>;)*) => {
        $(
            #[kani::proof]
            #[kani::unwind($unwind)]
            fn $name() {
                $check::<$($arg),*>();
            }
        )*
    };
}

// The sizes. Items are read at 1 byte (the smallest), at 2 bytes (the smallest that can be cut
// short), and at 64 bytes (`vSpendAuthSigsSapling` is `byte[64] [nSpendsSapling]`, Protocol
// Spec §7.1). Items are written at 1, 2 and 8 bytes (an amount, in ZIP 244's
// `amounts_sig_digest`), 64 and 192 bytes (`vSpendProofsSapling` is `byte[192]
// [nSpendsSapling]`). 192-byte items are not read: Kani gave no answer on them in 15 minutes.
// The count is any `usize`, which has 64 bits on the target Kani checks.
//
// The costly sizes are checked of `read` alone. In the crate's source `read` only calls
// `read_collected`, which only calls `read_collected_mut`, so what holds of `read` has passed
// through all three; that rests on reading the source. The costly sizes are the 64-byte
// items; five items, in the first two kinds of check, since a `Vec` of items of 2 to 1024
// bytes has room for four at first and moves at the fifth (`min_non_zero_cap`, in the standard
// library's `alloc/src/raw_vec/mod.rs`); and errors that carry a tag. The third kind of check
// is cheap, and lets five calls succeed on each reader.
//
// No check lets more than five calls succeed, reads into anything but a `Vec`, or writes from
// anything but a slice.
checks! {
    read_reads_items_of_1_byte                  = (unwind 6, compare 5)    reads_the_items::<ReadFn, 1, 4>;
    read_collected_reads_items_of_1_byte        = (unwind 6, compare 5)    reads_the_items::<ReadCollected, 1, 4>;
    read_collected_mut_reads_items_of_1_byte    = (unwind 6, compare 5)    reads_the_items::<ReadCollectedMut, 1, 4>;
    read_reads_5_items_of_2_bytes               = (unwind 7, compare 12)   reads_the_items::<ReadFn, 2, 11>;
    read_collected_reads_items_of_2_bytes       = (unwind 4, compare 6)    reads_the_items::<ReadCollected, 2, 5>;
    read_collected_mut_reads_items_of_2_bytes   = (unwind 4, compare 6)    reads_the_items::<ReadCollectedMut, 2, 5>;
    read_reads_items_of_64_bytes                = (unwind 4, compare 130)  reads_the_items::<ReadFn, 64, 129>;
    write_writes_items_of_1_byte                = (unwind 5, compare 2)    writes_the_items::<WriteFn, 1, 3, 3>;
    write_writes_items_of_2_bytes               = (unwind 5, compare 3)    writes_the_items::<WriteFn, 2, 3, 6>;
    write_writes_items_of_8_bytes               = (unwind 5, compare 9)    writes_the_items::<WriteFn, 8, 3, 24>;
    write_writes_items_of_64_bytes              = (unwind 5, compare 65)   writes_the_items::<WriteFn, 64, 3, 192>;
    write_writes_items_of_192_bytes             = (unwind 5, compare 193)  writes_the_items::<WriteFn, 192, 3, 576>;
    read_reads_in_order_and_stops               = (unwind 5)  reads_in_order_and_stops::<ReadFn, 2, 3, true>;
    read_collected_reads_in_order_and_stops     = (unwind 5)  reads_in_order_and_stops::<ReadCollected, 2, 3, false>;
    read_collected_mut_reads_in_order_and_stops = (unwind 5)  reads_in_order_and_stops::<ReadCollectedMut, 2, 3, false>;
    read_reads_5_items_in_order                 = (unwind 8)  reads_in_order_and_stops::<ReadFn, 3, 6, false>;
    write_writes_in_order_and_stops             = (unwind 5)  writes_in_order_and_stops::<WriteFn, 2, 3, 4, true>;
    write_writes_5_items_in_order               = (unwind 8)  writes_in_order_and_stops::<WriteFn, 5, 6, 10, false>;
    read_never_touches_the_reader               = (unwind 8)  never_touches_the_reader::<ReadFn, 5>;
    read_collected_never_touches_the_reader     = (unwind 8)  never_touches_the_reader::<ReadCollected, 5>;
    read_collected_mut_never_touches_the_reader = (unwind 8)  never_touches_the_reader::<ReadCollectedMut, 5>;
    write_never_touches_the_writer              = (unwind 8)  never_touches_the_writer::<WriteFn, 5>;
}

// Controls. Each must FAIL, on the claim it names.

/// Reads one item too few.
struct OneItemTooFew;
/// Reads one item too many.
struct OneItemTooMany;
/// Gives the items in reverse order.
struct ItemsReversed;
/// Gives the items without the last.
struct LastItemDropped;
/// Gives at most four items.
struct FifthItemDropped;
/// Calls the item reader once more when its first call fails.
struct CallsAgainAfterAnError;
/// Calls the item reader again when its first call fails with `Interrupted`.
struct RetriesWhenInterrupted;
/// Gives no items, and no error, when a call fails.
struct ErrorSwallowed;
/// Fails after reading the items.
struct FailsAfterReading;
/// Gives an error of another kind than the failing call's.
struct ErrorKindChanged;
/// Gives an error of the failing call's kind, without what it carried.
struct ErrorRebuilt;
/// Reads a byte from the reader before reading the items.
struct TakesAByteFirst;
/// Reads a byte from the reader between one item and the next.
struct TakesAByteBetween;
/// Reads a byte from the reader after reading the items.
struct TakesAByteAfter;

impl ArrayReader for OneItemTooFew {
    fn read<R: Read, E, F>(reader: R, count: usize, func: F) -> io::Result<Vec<E>>
    where
        F: Fn(&mut R) -> io::Result<E>,
    {
        Array::read(reader, count.saturating_sub(1), func)
    }
}

impl ArrayReader for OneItemTooMany {
    fn read<R: Read, E, F>(reader: R, count: usize, func: F) -> io::Result<Vec<E>>
    where
        F: Fn(&mut R) -> io::Result<E>,
    {
        Array::read(reader, count.saturating_add(1), func)
    }
}

impl ArrayReader for ItemsReversed {
    fn read<R: Read, E, F>(reader: R, count: usize, func: F) -> io::Result<Vec<E>>
    where
        F: Fn(&mut R) -> io::Result<E>,
    {
        let mut items = Array::read(reader, count, func)?;
        items.reverse();
        Ok(items)
    }
}

impl ArrayReader for LastItemDropped {
    fn read<R: Read, E, F>(reader: R, count: usize, func: F) -> io::Result<Vec<E>>
    where
        F: Fn(&mut R) -> io::Result<E>,
    {
        let mut items = Array::read(reader, count, func)?;
        items.pop();
        Ok(items)
    }
}

impl ArrayReader for FifthItemDropped {
    fn read<R: Read, E, F>(reader: R, count: usize, func: F) -> io::Result<Vec<E>>
    where
        F: Fn(&mut R) -> io::Result<E>,
    {
        let mut items = Array::read(reader, count, func)?;
        items.truncate(4);
        Ok(items)
    }
}

impl ArrayReader for CallsAgainAfterAnError {
    fn read<R: Read, E, F>(reader: R, count: usize, func: F) -> io::Result<Vec<E>>
    where
        F: Fn(&mut R) -> io::Result<E>,
    {
        let first = Cell::new(true);
        Array::read(reader, count, |r| {
            let result = func(r);
            if result.is_err() && first.get() {
                let _ = func(r);
            }
            first.set(false);
            result
        })
    }
}

impl ArrayReader for RetriesWhenInterrupted {
    fn read<R: Read, E, F>(reader: R, count: usize, func: F) -> io::Result<Vec<E>>
    where
        F: Fn(&mut R) -> io::Result<E>,
    {
        let first = Cell::new(true);
        Array::read(reader, count, |r| {
            let result = func(r);
            let retry = first.get()
                && matches!(&result, Err(e) if e.kind() == io::ErrorKind::Interrupted);
            first.set(false);
            if retry { func(r) } else { result }
        })
    }
}

impl ArrayReader for ErrorSwallowed {
    fn read<R: Read, E, F>(reader: R, count: usize, func: F) -> io::Result<Vec<E>>
    where
        F: Fn(&mut R) -> io::Result<E>,
    {
        Array::read(reader, count, func).or_else(|_| Ok(Vec::new()))
    }
}

impl ArrayReader for FailsAfterReading {
    fn read<R: Read, E, F>(reader: R, count: usize, func: F) -> io::Result<Vec<E>>
    where
        F: Fn(&mut R) -> io::Result<E>,
    {
        Array::read(reader, count, func)?;
        Err(io::Error::from(io::ErrorKind::Other))
    }
}

/// A kind that is not `kind`.
fn another_kind(kind: io::ErrorKind) -> io::ErrorKind {
    if kind == io::ErrorKind::Other { io::ErrorKind::NotFound } else { io::ErrorKind::Other }
}

impl ArrayReader for ErrorKindChanged {
    fn read<R: Read, E, F>(reader: R, count: usize, func: F) -> io::Result<Vec<E>>
    where
        F: Fn(&mut R) -> io::Result<E>,
    {
        Array::read(reader, count, func).map_err(|e| io::Error::from(another_kind(e.kind())))
    }
}

impl ArrayReader for ErrorRebuilt {
    fn read<R: Read, E, F>(reader: R, count: usize, func: F) -> io::Result<Vec<E>>
    where
        F: Fn(&mut R) -> io::Result<E>,
    {
        Array::read(reader, count, func).map_err(|e| io::Error::from(e.kind()))
    }
}

impl ArrayReader for TakesAByteFirst {
    fn read<R: Read, E, F>(mut reader: R, count: usize, func: F) -> io::Result<Vec<E>>
    where
        F: Fn(&mut R) -> io::Result<E>,
    {
        let mut byte = [0u8; 1];
        let _ = reader.read(&mut byte);
        Array::read(reader, count, func)
    }
}

impl ArrayReader for TakesAByteBetween {
    fn read<R: Read, E, F>(reader: R, count: usize, func: F) -> io::Result<Vec<E>>
    where
        F: Fn(&mut R) -> io::Result<E>,
    {
        let first = Cell::new(true);
        Array::read(reader, count, |r| {
            if !first.get() {
                let mut byte = [0u8; 1];
                let _ = r.read(&mut byte);
            }
            first.set(false);
            func(r)
        })
    }
}

impl ArrayReader for TakesAByteAfter {
    fn read<R: Read, E, F>(mut reader: R, count: usize, func: F) -> io::Result<Vec<E>>
    where
        F: Fn(&mut R) -> io::Result<E>,
    {
        let result = Array::read(&mut reader, count, |r: &mut &mut R| func(&mut **r));
        let mut byte = [0u8; 1];
        let _ = reader.read(&mut byte);
        result
    }
}

/// Does not write the first item.
struct FirstItemSkipped;
/// Writes the first item after the others.
struct FirstItemLast;
/// Writes the first item twice.
struct FirstItemTwice;
/// Goes on to the next item after an item fails.
struct GoesOnAfterAnError;
/// Gives no error when a call fails.
struct WriteErrorSwallowed;
/// Fails after writing the items.
struct FailsAfterWriting;
/// Gives an error of another kind than the failing call's.
struct WriteErrorKindChanged;
/// Gives an error of the failing call's kind, without what it carried.
struct WriteErrorRebuilt;
/// Writes a byte to the writer before writing the items.
struct WritesAByteFirst;
/// Writes a byte to the writer between one item and the next.
struct WritesAByteBetween;
/// Writes a byte to the writer after writing the items.
struct WritesAByteAfter;
/// Flushes the writer after writing the items.
struct FlushesAtTheEnd;

impl ArrayWriter for FirstItemSkipped {
    fn write<W: Write, E, I: IntoIterator<Item = E>, F>(writer: W, items: I, func: F) -> io::Result<()>
    where
        F: Fn(&mut W, &E) -> io::Result<()>,
    {
        Array::write(writer, items.into_iter().skip(1), func)
    }
}

impl ArrayWriter for FirstItemLast {
    fn write<W: Write, E, I: IntoIterator<Item = E>, F>(writer: W, items: I, func: F) -> io::Result<()>
    where
        F: Fn(&mut W, &E) -> io::Result<()>,
    {
        let mut items = items.into_iter();
        let first = items.next();
        Array::write(writer, items.chain(first), func)
    }
}

impl ArrayWriter for FirstItemTwice {
    fn write<W: Write, E, I: IntoIterator<Item = E>, F>(writer: W, items: I, func: F) -> io::Result<()>
    where
        F: Fn(&mut W, &E) -> io::Result<()>,
    {
        let first = Cell::new(true);
        Array::write(writer, items, |w, item| {
            if first.replace(false) {
                func(w, item)?;
            }
            func(w, item)
        })
    }
}

impl ArrayWriter for GoesOnAfterAnError {
    fn write<W: Write, E, I: IntoIterator<Item = E>, F>(writer: W, items: I, func: F) -> io::Result<()>
    where
        F: Fn(&mut W, &E) -> io::Result<()>,
    {
        let first = RefCell::new(None);
        let result = Array::write(writer, items, |w, item| {
            if let Err(e) = func(w, item) {
                first.borrow_mut().get_or_insert(e);
            }
            Ok(())
        });
        match first.into_inner() {
            Some(e) => Err(e),
            None => result,
        }
    }
}

impl ArrayWriter for WriteErrorSwallowed {
    fn write<W: Write, E, I: IntoIterator<Item = E>, F>(writer: W, items: I, func: F) -> io::Result<()>
    where
        F: Fn(&mut W, &E) -> io::Result<()>,
    {
        Array::write(writer, items, func).or(Ok(()))
    }
}

impl ArrayWriter for FailsAfterWriting {
    fn write<W: Write, E, I: IntoIterator<Item = E>, F>(writer: W, items: I, func: F) -> io::Result<()>
    where
        F: Fn(&mut W, &E) -> io::Result<()>,
    {
        Array::write(writer, items, func)?;
        Err(io::Error::from(io::ErrorKind::Other))
    }
}

impl ArrayWriter for WriteErrorKindChanged {
    fn write<W: Write, E, I: IntoIterator<Item = E>, F>(writer: W, items: I, func: F) -> io::Result<()>
    where
        F: Fn(&mut W, &E) -> io::Result<()>,
    {
        Array::write(writer, items, func).map_err(|e| io::Error::from(another_kind(e.kind())))
    }
}

impl ArrayWriter for WriteErrorRebuilt {
    fn write<W: Write, E, I: IntoIterator<Item = E>, F>(writer: W, items: I, func: F) -> io::Result<()>
    where
        F: Fn(&mut W, &E) -> io::Result<()>,
    {
        Array::write(writer, items, func).map_err(|e| io::Error::from(e.kind()))
    }
}

impl ArrayWriter for WritesAByteFirst {
    fn write<W: Write, E, I: IntoIterator<Item = E>, F>(mut writer: W, items: I, func: F) -> io::Result<()>
    where
        F: Fn(&mut W, &E) -> io::Result<()>,
    {
        let _ = writer.write(&[0u8]);
        Array::write(writer, items, func)
    }
}

impl ArrayWriter for WritesAByteBetween {
    fn write<W: Write, E, I: IntoIterator<Item = E>, F>(writer: W, items: I, func: F) -> io::Result<()>
    where
        F: Fn(&mut W, &E) -> io::Result<()>,
    {
        let first = Cell::new(true);
        Array::write(writer, items, |w, item| {
            if !first.get() {
                let _ = w.write(&[0u8]);
            }
            first.set(false);
            func(w, item)
        })
    }
}

impl ArrayWriter for WritesAByteAfter {
    fn write<W: Write, E, I: IntoIterator<Item = E>, F>(mut writer: W, items: I, func: F) -> io::Result<()>
    where
        F: Fn(&mut W, &E) -> io::Result<()>,
    {
        let result = Array::write(&mut writer, items, |w: &mut &mut W, item| func(&mut **w, item));
        let _ = writer.write(&[0u8]);
        result
    }
}

impl ArrayWriter for FlushesAtTheEnd {
    fn write<W: Write, E, I: IntoIterator<Item = E>, F>(mut writer: W, items: I, func: F) -> io::Result<()>
    where
        F: Fn(&mut W, &E) -> io::Result<()>,
    {
        let result = Array::write(&mut writer, items, |w: &mut &mut W, item| func(&mut **w, item));
        let _ = writer.flush();
        result
    }
}

checks! {
    control_one_item_too_few             = (unwind 6, compare 5, fails "an accepted input holds count items")          reads_the_items::<OneItemTooFew, 1, 4>;
    control_one_item_too_many            = (unwind 7, compare 5, fails "a rejected input does not hold count items")   reads_the_items::<OneItemTooMany, 1, 4>;
    control_fifth_item_dropped           = (unwind 7, compare 12, fails "exactly count items are given")               reads_the_items::<FifthItemDropped, 2, 11>;
    control_items_reversed               = (unwind 6, compare 5, fails "item i is the i-th run of K bytes")            reads_the_items::<ItemsReversed, 1, 4>;
    control_byte_taken_after_the_items   = (unwind 6, compare 5, fails "the bytes after the items are left")           reads_the_items::<TakesAByteAfter, 1, 4>;
    control_write_fails                  = (unwind 5, compare 3, fails "the list is written")                          writes_the_items::<FailsAfterWriting, 2, 3, 6>;
    control_first_item_skipped           = (unwind 5, compare 3, fails "K bytes are written for each item")            writes_the_items::<FirstItemSkipped, 2, 3, 6>;
    control_first_item_last              = (unwind 5, compare 3, fails "the i-th run of K bytes is item i")            writes_the_items::<FirstItemLast, 2, 3, 6>;

    control_one_call_too_many            = (unwind 6, fails "at most count calls are made")                            reads_in_order_and_stops::<OneItemTooMany, 2, 3, false>;
    control_byte_taken_first             = (unwind 5, fails "each call starts where the one before left")              reads_in_order_and_stops::<TakesAByteFirst, 2, 3, false>;
    control_byte_taken_between           = (unwind 5, fails "each call starts where the one before left")              reads_in_order_and_stops::<TakesAByteBetween, 2, 3, false>;
    control_called_after_an_error        = (unwind 5, fails "no call is made after a call that failed")                reads_in_order_and_stops::<CallsAgainAfterAnError, 2, 3, false>;
    control_retried_when_interrupted     = (unwind 5, fails "no call is made after a call that failed")                reads_in_order_and_stops::<RetriesWhenInterrupted, 2, 3, false>;
    control_byte_taken_after_the_calls   = (unwind 5, fails "the bytes left are those the last call left")             reads_in_order_and_stops::<TakesAByteAfter, 2, 3, false>;
    control_one_call_too_few             = (unwind 5, fails "on success count calls were made")                        reads_in_order_and_stops::<OneItemTooFew, 2, 3, false>;
    control_error_swallowed              = (unwind 5, fails "on success the last call succeeded")                      reads_in_order_and_stops::<ErrorSwallowed, 2, 3, false>;
    control_last_item_dropped            = (unwind 5, fails "on success count items are given")                        reads_in_order_and_stops::<LastItemDropped, 2, 3, false>;
    control_fifth_item_dropped_in_order  = (unwind 8, fails "on success count items are given")                        reads_in_order_and_stops::<FifthItemDropped, 3, 6, false>;
    control_items_reversed_in_order      = (unwind 5, fails "item i is what call i returned")                          reads_in_order_and_stops::<ItemsReversed, 2, 3, false>;
    control_read_fails                   = (unwind 5, fails "on failure the last call failed")                         reads_in_order_and_stops::<FailsAfterReading, 2, 3, false>;
    control_error_kind_changed           = (unwind 5, fails "the error has the kind the failing call gave")            reads_in_order_and_stops::<ErrorKindChanged, 2, 3, false>;
    control_error_rebuilt                = (unwind 5, fails "the error carries what the failing call's error carried") reads_in_order_and_stops::<ErrorRebuilt, 2, 3, true>;

    control_first_item_twice             = (unwind 5, fails "at most one call is made for each item")                  writes_in_order_and_stops::<FirstItemTwice, 2, 3, 4, false>;
    control_byte_written_first           = (unwind 5, fails "each call starts with the room the one before left")      writes_in_order_and_stops::<WritesAByteFirst, 2, 3, 4, false>;
    control_byte_written_between         = (unwind 5, fails "each call starts with the room the one before left")      writes_in_order_and_stops::<WritesAByteBetween, 2, 3, 4, false>;
    control_first_item_last_in_order     = (unwind 5, fails "call i is given item i")                                  writes_in_order_and_stops::<FirstItemLast, 2, 3, 4, false>;
    control_goes_on_after_an_error       = (unwind 5, fails "no call is made after a call that failed")                writes_in_order_and_stops::<GoesOnAfterAnError, 2, 3, 4, false>;
    control_byte_written_after_the_calls = (unwind 5, fails "the room left is what the last call left")                writes_in_order_and_stops::<WritesAByteAfter, 2, 3, 4, false>;
    control_first_item_skipped_in_order  = (unwind 5, fails "on success one call was made for each item")              writes_in_order_and_stops::<FirstItemSkipped, 2, 3, 4, false>;
    control_write_error_swallowed        = (unwind 5, fails "on success the last call succeeded")                      writes_in_order_and_stops::<WriteErrorSwallowed, 2, 3, 4, false>;
    control_write_fails_in_order         = (unwind 5, fails "on failure the last call failed")                         writes_in_order_and_stops::<FailsAfterWriting, 2, 3, 4, false>;
    control_write_error_kind_changed     = (unwind 5, fails "the error has the kind the failing call gave")            writes_in_order_and_stops::<WriteErrorKindChanged, 2, 3, 4, false>;
    control_write_error_rebuilt          = (unwind 5, fails "the error carries what the failing call's error carried") writes_in_order_and_stops::<WriteErrorRebuilt, 2, 3, 4, true>;

    control_reader_read_from             = (unwind 8, fails "the reader was read from")                                never_touches_the_reader::<TakesAByteFirst, 5>;
    control_reader_one_call_too_few      = (unwind 8, fails "a read that succeeds made count calls")                   never_touches_the_reader::<OneItemTooFew, 5>;
    control_writer_written_to            = (unwind 8, fails "the writer was written to")                               never_touches_the_writer::<WritesAByteFirst, 5>;
    control_writer_flushed               = (unwind 8, fails "the writer was flushed")                                  never_touches_the_writer::<FlushesAtTheEnd, 5>;
    control_writer_one_call_too_few      = (unwind 8, fails "a write that succeeds made one call for each item")       never_touches_the_writer::<FirstItemSkipped, 5>;
}
