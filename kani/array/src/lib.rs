//! Kani checks of the four `Array` functions of `zcash_encoding` 0.5.1.
//!
//! Each kind of check asks of the Rust what Lean proves:
//!
//! 1. Items of a fixed number of bytes: the bytes read are the right bytes, in the right items.
//!    `decode?_bytes_eq_some_iff` and `length_encode_bytes` of `Zcash.Encoding.Array`, at a few
//!    sizes.
//!
//! To review: the two checks and the table.
#![cfg(kani)]

use corez::io::{self, Read, Write};
use zcash_encoding::Array;

/// One of the three readers. Every check reads into a `Vec`, with an item reader that is an
/// `Fn`.
trait ArrayReader {
    fn read<R: Read, E, F>(reader: R, count: usize, func: F) -> io::Result<Vec<E>>
    where
        F: Fn(&mut R) -> io::Result<E>;
}

/// `Array::write`.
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

// `unwind` bounds every loop but one. Where a check compares two runs of bytes, CBMC takes
// one turn of a loop of its own for each byte; `run.sh` bounds that loop by `compare`, the
// longest run compared plus one.
macro_rules! checks {
    ($($name:ident = (unwind $unwind:literal $(, compare $compare:literal)?)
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
// items, and five items, since a `Vec` of items of 2 to 1024 bytes has room for four at first
// and moves at the fifth (`min_non_zero_cap`, in the standard library's
// `alloc/src/raw_vec/mod.rs`).
//
// No check reads into anything but a `Vec`, or writes from anything but a slice.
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
}
