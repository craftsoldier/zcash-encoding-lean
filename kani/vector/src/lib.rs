//! Kani checks of the nine `Vector` functions of `zcash_encoding` 0.5.1, and of
//! `CompactSize::serialized_size`.
//!
//! Each check asks of the Rust what Lean proves of the transcription in
//! `Zcash.Encoding.Vector.Model`. `Vector` is a count followed by what `Array` reads or writes,
//! and the count and `Array` have checks of their own (`kani/compactsize`, `kani/array`). The
//! checks here are of what `Vector` adds: that the count read is the count used, that a refused
//! count stops everything after it, the loop of `read_bytes`, the length a writer reports, and
//! the two size functions.
//!
//! 1. The readers, on a count of each width: `read_eq_ok_iff`, and `read_calls_le_div` with the
//!    item reader left open.
//! 2. `read_bytes`: `readBytes_eq_ok_iff` at fixed counts, and `readChunks_eq_error_of_le` for
//!    the first request.
//! 3. The writers: `writeSized_eq`, `writeSized_of_gt` and `writeSized_eq_error` with the length
//!    the iterator reports left open, then `write`, `write_nonempty` and `write_bytes`, and
//!    `writeBytes_eq_error`.
//! 4. The sizes: `Count.serializedSize_eq_length_encode` and `serializedSizeOfU8Vec_eq_length`.
//!
//! To review: `encode`, the checks, and the table. A line of the table that says `covers` gives
//! the number of cases Kani must show the check to reach; the check's comment says which.
//!
//! Not checked here, and why, is at the table.
#![cfg(kani)]

use core::cell::Cell;
use corez::io::{self, Read, Write};
use nonempty::NonEmpty;
use zcash_encoding::{CompactSize, Vector};

/// The limit, as a number, not taken from the crate.
const LIMIT: u64 = 0x0200_0000;

/// ZIP 204's table: the encoding of `n`, and its length. Written from the ZIP, not the crate;
/// the same function as in `kani/compactsize`.
fn encode(n: u64) -> ([u8; 9], usize) {
    let mut out = [0u8; 9];
    if n <= 252 {
        out[0] = n as u8;
        (out, 1)
    } else if n <= 0xFFFF {
        out[0] = 0xFD;
        out[1..3].copy_from_slice(&(n as u16).to_le_bytes());
        (out, 3)
    } else if n <= 0xFFFF_FFFF {
        out[0] = 0xFE;
        out[1..5].copy_from_slice(&(n as u32).to_le_bytes());
        (out, 5)
    } else {
        out[0] = 0xFF;
        out[1..9].copy_from_slice(&n.to_le_bytes());
        (out, 9)
    }
}

// The functions under check. Each is reached through a trait, so that a check can be run on
// another function in its place. Items are single bytes throughout.

/// One of the three readers.
trait Reader {
    fn read<R: Read, F: Fn(&mut R) -> io::Result<u8>>(reader: R, func: F) -> io::Result<Vec<u8>>;
}

/// `Vector::read_bytes`.
trait BytesReader {
    fn read_bytes<R: Read>(reader: R) -> io::Result<Vec<u8>>;
}

/// `Vector::write_sized`.
trait SizedWriter {
    fn write_sized<'a, W: Write, I: Iterator<Item = &'a u8> + ExactSizeIterator, F: Fn(&mut W, &'a u8) -> io::Result<()>>(
        writer: W,
        items: I,
        func: F,
    ) -> io::Result<()>;
}

/// `Vector::write`.
trait SliceWriter {
    fn write<W: Write, F: Fn(&mut W, &u8) -> io::Result<()>>(writer: W, items: &[u8], func: F) -> io::Result<()>;
}

/// `Vector::write_nonempty`.
trait NonEmptyWriter {
    fn write_nonempty<W: Write, F: Fn(&mut W, &u8) -> io::Result<()>>(
        writer: W,
        list: &NonEmpty<u8>,
        func: F,
    ) -> io::Result<()>;
}

/// `Vector::write_bytes`.
trait BytesWriter {
    fn write_bytes<W: Write>(writer: W, bytes: &[u8]) -> io::Result<()>;
}

/// `CompactSize::serialized_size` and `Vector::serialized_size_of_u8_vec`.
trait Sizes {
    fn of_count(n: usize) -> usize;
    fn of_bytes(bytes: &[u8]) -> usize;
}

struct ReadFn;
struct ReadCollected;
struct ReadCollectedMut;
/// The crate's own function, for every trait but `Reader`.
struct Crate;

impl Reader for ReadFn {
    fn read<R: Read, F: Fn(&mut R) -> io::Result<u8>>(reader: R, func: F) -> io::Result<Vec<u8>> {
        Vector::read(reader, func)
    }
}

impl Reader for ReadCollected {
    fn read<R: Read, F: Fn(&mut R) -> io::Result<u8>>(reader: R, func: F) -> io::Result<Vec<u8>> {
        Vector::read_collected(reader, func)
    }
}

impl Reader for ReadCollectedMut {
    fn read<R: Read, F: Fn(&mut R) -> io::Result<u8>>(reader: R, func: F) -> io::Result<Vec<u8>> {
        Vector::read_collected_mut(reader, func)
    }
}

impl BytesReader for Crate {
    fn read_bytes<R: Read>(reader: R) -> io::Result<Vec<u8>> {
        Vector::read_bytes(reader)
    }
}

impl SizedWriter for Crate {
    fn write_sized<'a, W: Write, I: Iterator<Item = &'a u8> + ExactSizeIterator, F: Fn(&mut W, &'a u8) -> io::Result<()>>(
        writer: W,
        items: I,
        func: F,
    ) -> io::Result<()> {
        Vector::write_sized(writer, items, func)
    }
}

impl SliceWriter for Crate {
    fn write<W: Write, F: Fn(&mut W, &u8) -> io::Result<()>>(writer: W, items: &[u8], func: F) -> io::Result<()> {
        Vector::write(writer, items, func)
    }
}

impl NonEmptyWriter for Crate {
    fn write_nonempty<W: Write, F: Fn(&mut W, &u8) -> io::Result<()>>(
        writer: W,
        list: &NonEmpty<u8>,
        func: F,
    ) -> io::Result<()> {
        Vector::write_nonempty(writer, list, func)
    }
}

impl BytesWriter for Crate {
    fn write_bytes<W: Write>(writer: W, bytes: &[u8]) -> io::Result<()> {
        Vector::write_bytes(writer, bytes)
    }
}

impl Sizes for Crate {
    fn of_count(n: usize) -> usize {
        CompactSize::serialized_size(n)
    }
    fn of_bytes(bytes: &[u8]) -> usize {
        Vector::serialized_size_of_u8_vec(bytes)
    }
}

// 1. The readers.

/// Reads an item: the next byte, or an error if none is left.
fn next_byte<R: Read>(r: &mut R) -> io::Result<u8> {
    let mut item = [0u8; 1];
    r.read_exact(&mut item)?;
    Ok(item[0])
}

/// An input of `N` = `W + T` bytes: a count written in `W` bytes (1, 3, 5 or 9) whose value is
/// any that `W` bytes can spell, then any `T` bytes. Returns the input and the value spelled.
/// The width is fixed so that Kani is not asked about a count of 65,535 on an input of 3 bytes:
/// with the width free it gave no answer on 9 bytes.
fn count_of_width<const W: usize, const N: usize>() -> ([u8; N], u64) {
    let mut buf: [u8; N] = kani::any();
    match W {
        1 => kani::assume(buf[0] < 253),
        3 => buf[0] = 253,
        5 => buf[0] = 254,
        _ => buf[0] = 255,
    }
    let n: u64 = match W {
        1 => buf[0] as u64,
        3 => u16::from_le_bytes([buf[1], buf[2]]) as u64,
        5 => u32::from_le_bytes([buf[1], buf[2], buf[3], buf[4]]) as u64,
        _ => u64::from_le_bytes([buf[1], buf[2], buf[3], buf[4], buf[5], buf[6], buf[7], buf[8]]),
    };
    (buf, n)
}

/// For any count of width `W` followed by any `T` bytes, with items of one byte: a count in a
/// longer form than it needs, or above the limit, is refused, and no item is read. A count that
/// the bytes after it can pay for gives that many items, in order, and leaves the rest. A count
/// larger than the bytes left is refused after one call for each byte and the call that fails.
///
/// Reached, by width: at 1 byte a count within the limit and a read that succeeds; at 3 bytes a
/// count within the limit and a longer form; at 5 bytes those two and a count above the limit;
/// at 9 bytes a longer form and a count above the limit. A read that succeeds is reached at one
/// byte only: at three bytes it needs 253 items.
fn reads_count<A: Reader, const W: usize, const T: usize, const N: usize>() {
    assert!(N == W + T, "the table gives N as W + T");
    let (buf, n) = count_of_width::<W, N>();
    let shortest = encode(n).1 == W;
    let valid = shortest && n <= LIMIT;
    let calls = Cell::new(0usize);
    let mut rest = &buf[..];
    let result = A::read(&mut rest, |r| {
        calls.set(calls.get() + 1);
        next_byte(r)
    });
    kani::cover!(valid, "a count in shortest form within the limit");
    kani::cover!(!shortest, "a count in a longer form");
    kani::cover!(shortest && n > LIMIT, "a count above the limit");
    kani::cover!(result.is_ok(), "a read that succeeds");
    if !valid {
        assert!(result.is_err(), "a long-form count or one above the limit is refused");
        assert!(calls.get() == 0, "no item is read after a refused count");
    } else if n <= T as u64 {
        let c = n as usize;
        assert!(result.is_ok(), "a count and that many items is read");
        if let Ok(items) = result {
            assert!(items.len() == c, "exactly count items are given");
            assert!(rest.len() == T - c, "the bytes after the items are left");
            let i: usize = kani::any();
            kani::assume(i < c);
            assert!(items[i] == buf[W + i], "item i is byte i after the count");
        }
    } else {
        assert!(result.is_err(), "a count larger than the bytes left is refused");
        assert!(calls.get() == T + 1, "one call for each byte left, and the call that fails");
    }
}

/// The same input with the item reader left open: on each call Kani chooses whether it fails,
/// and otherwise whether it takes one byte or two. No call follows a refused count; at most
/// count calls are made; and at most one call for each byte left, and one that fails.
///
/// Reached: at 1 byte a read that takes every byte left one at a time, and a read that
/// succeeds; at 5 bytes the first of these.
fn reads_with_any_item<A: Reader, const W: usize, const T: usize, const N: usize>() {
    assert!(N == W + T, "the table gives N as W + T");
    let (buf, n) = count_of_width::<W, N>();
    let valid = encode(n).1 == W && n <= LIMIT;
    let calls = Cell::new(0usize);
    let mut rest = &buf[..];
    let result = A::read(&mut rest, |r| {
        calls.set(calls.get() + 1);
        if kani::any() {
            return Err(io::Error::from(io::ErrorKind::InvalidData));
        }
        let item = next_byte(r)?;
        if kani::any() {
            next_byte(r)?;
        }
        Ok(item)
    });
    kani::cover!(valid && calls.get() == T + 1, "every byte left is taken one at a time");
    kani::cover!(result.is_ok(), "a read that succeeds");
    if !valid {
        assert!(calls.get() == 0, "no call is made after a refused count");
    } else {
        assert!(calls.get() as u64 <= n, "at most count calls are made");
        assert!(calls.get() <= T + 1, "at most one call for each byte left, and one that fails");
    }
}

// 2. `read_bytes`. Its count is a fixed number in each check: with the count free Kani ran out
// of memory, on a buffer whose size it did not know.

/// For the count `C`, written in `W` bytes, followed by any `T` bytes: when `C` is at most `T`
/// the read gives those `C` bytes and leaves the rest, and otherwise it fails.
fn reads_bytes<A: BytesReader, const C: usize, const W: usize, const T: usize, const N: usize>() {
    assert!(N == W + T, "the table gives N as W + T");
    let (count, k) = encode(C as u64);
    assert!(k == W, "the table gives W as the width of C");
    let mut buf: [u8; N] = kani::any();
    buf[..W].copy_from_slice(&count[..W]);
    let mut rest = &buf[..];
    let result = A::read_bytes(&mut rest);
    if C <= T {
        assert!(result.is_ok(), "a count and that many bytes is read");
        if let Ok(bytes) = result {
            assert!(bytes.len() == C, "exactly count bytes are given");
            assert!(rest.len() == T - C, "the bytes after the bytes read are left");
            let j: usize = kani::any();
            kani::assume(j < C);
            assert!(bytes[j] == buf[W + j], "byte j is byte j after the count");
        }
    } else {
        assert!(result.is_err(), "a count larger than the bytes left fails");
    }
}

/// A reader over a slice that records the number of requests made of it and the largest.
struct Recording<'a> {
    data: &'a [u8],
    requests: usize,
    largest: usize,
}

impl Read for Recording<'_> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        self.requests += 1;
        if buf.len() > self.largest {
            self.largest = buf.len();
        }
        self.data.read(buf)
    }
    fn read_exact(&mut self, buf: &mut [u8]) -> io::Result<()> {
        self.requests += 1;
        if buf.len() > self.largest {
            self.largest = buf.len();
        }
        self.data.read_exact(buf)
    }
}

/// A count that must be refused: `0x02000001`, one above the limit, with nothing after it
/// (`LONG` false), or 2 written in three bytes, with any two bytes after it (`LONG` true). The
/// count is refused, and the only requests made are the two that read it.
fn refuses_bytes_count<A: BytesReader, const LONG: bool>() {
    let above = [254u8, 0x01, 0x00, 0x00, 0x02];
    let after: [u8; 2] = kani::any();
    let long = [253u8, 2, 0, after[0], after[1]];
    let input: &[u8] = if LONG { &long } else { &above };
    let mut reader = Recording { data: input, requests: 0, largest: 0 };
    let result = A::read_bytes(&mut reader);
    assert!(result.is_err(), "the count of bytes is refused");
    assert!(reader.requests == 2, "nothing is asked for after a refused count");
}

/// On the count `C`, above 4096 and within the limit, with no bytes after it: the read fails,
/// and the largest request made is of 4096 bytes. The reader is asked before it is known to
/// have no bytes, so the request shows without `C` bytes of input. A refused count is never
/// followed by a request, so the request also shows that `C` was accepted.
fn first_request<A: BytesReader, const C: usize>() {
    assert!(C > 4096 && C as u64 <= LIMIT, "the table gives a count above one request and within the limit");
    let (count, k) = encode(C as u64);
    let mut reader = Recording { data: &count[..k], requests: 0, largest: 0 };
    let result = A::read_bytes(&mut reader);
    assert!(result.is_err(), "the read fails with no bytes after the count");
    assert!(reader.largest == 4096, "the largest request is of 4096 bytes");
}

// 3. The writers.

/// An iterator that reports a length of its own choosing.
struct Reports<I> {
    inner: I,
    reported: usize,
}

impl<I: Iterator> Iterator for Reports<I> {
    type Item = I::Item;
    fn next(&mut self) -> Option<I::Item> {
        self.inner.next()
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.reported, Some(self.reported))
    }
}

impl<I: Iterator> ExactSizeIterator for Reports<I> {}

/// `write_sized` on any two items whose iterator reports any length whose count is written in
/// `W` bytes. Above the limit the write is refused, nothing is written and no item is written.
/// Otherwise the reported length's encoding is written, and then the two items.
///
/// Reached: a reported length within the limit at 1, 3 and 5 bytes, and one above it at 5 and 9.
fn writes_reported_length<A: SizedWriter, const W: usize>() {
    let items: [u8; 2] = kani::any();
    let reported: usize = kani::any();
    let (want, k) = encode(reported as u64);
    kani::assume(k == W);
    let calls = Cell::new(0usize);
    let mut out = [0u8; 16];
    let mut room = &mut out[..];
    let result = A::write_sized(&mut room, Reports { inner: items.iter(), reported }, |w, item| {
        calls.set(calls.get() + 1);
        w.write_all(&[*item])
    });
    let written = 16 - room.len();
    kani::cover!(reported as u64 > LIMIT, "a reported length above the limit");
    kani::cover!(reported as u64 <= LIMIT, "a reported length within the limit");
    if reported as u64 > LIMIT {
        assert!(result.is_err(), "a reported length above the limit is refused");
        assert!(calls.get() == 0, "no item is written when the length is refused");
        assert!(written == 0, "nothing is written when the length is refused");
    } else {
        assert!(result.is_ok(), "a reported length within the limit is written");
        assert!(written == k + 2, "the count and the two items are written");
        let i: usize = kani::any();
        kani::assume(i < k);
        assert!(out[i] == want[i], "the count written is the reported length's encoding");
        assert!(out[k] == items[0] && out[k + 1] == items[1], "the two items follow the count");
    }
}

/// `write_sized` on `L` items with a true length and the item writer left open: on each call
/// Kani chooses whether it fails. No item is written after one that failed, and the write fails
/// exactly when an item does.
///
/// Reached: an item that fails, and a write that succeeds.
fn stops_at_a_failed_item<A: SizedWriter, const L: usize, const B: usize>() {
    assert!(B == 1 + L && L < 253, "the table gives B as 1 + L");
    let items: [u8; L] = kani::any();
    let failed = Cell::new(false);
    let after = Cell::new(false);
    let mut out = [0u8; B];
    let mut room = &mut out[..];
    let result = A::write_sized(&mut room, items.iter(), |w, item| {
        if failed.get() {
            after.set(true);
        }
        if kani::any() {
            failed.set(true);
            return Err(io::Error::from(io::ErrorKind::InvalidData));
        }
        w.write_all(&[*item])
    });
    kani::cover!(failed.get(), "an item that fails");
    kani::cover!(result.is_ok(), "a write that succeeds");
    assert!(!after.get(), "no item is written after one that failed");
    assert!(result.is_err() == failed.get(), "the write fails exactly when an item fails");
}

/// The same for `write` on a slice of `L` items.
///
/// Reached: an item that fails, and a write that succeeds.
fn slice_stops_at_a_failed_item<A: SliceWriter, const L: usize, const B: usize>() {
    assert!(B == 1 + L && L < 253, "the table gives B as 1 + L");
    let items: [u8; L] = kani::any();
    let failed = Cell::new(false);
    let after = Cell::new(false);
    let mut out = [0u8; B];
    let mut room = &mut out[..];
    let result = A::write(&mut room, &items[..], |w, item| {
        if failed.get() {
            after.set(true);
        }
        if kani::any() {
            failed.set(true);
            return Err(io::Error::from(io::ErrorKind::InvalidData));
        }
        w.write_all(&[*item])
    });
    kani::cover!(failed.get(), "an item of the slice that fails");
    kani::cover!(result.is_ok(), "a write of the slice that succeeds");
    assert!(!after.get(), "no item of the slice is written after one that failed");
    assert!(result.is_err() == failed.get(), "the write of the slice fails exactly when an item fails");
}

/// The same for `write_nonempty` on a head and a tail of `TL` items.
///
/// Reached: an item that fails, and a write that succeeds.
fn list_stops_at_a_failed_item<A: NonEmptyWriter, const TL: usize, const B: usize>() {
    assert!(B == 2 + TL && TL < 252, "the table gives B as 2 + TL");
    let head: u8 = kani::any();
    let tail: [u8; TL] = kani::any();
    let list = NonEmpty { head, tail: tail.to_vec() };
    let failed = Cell::new(false);
    let after = Cell::new(false);
    let mut out = [0u8; B];
    let mut room = &mut out[..];
    let result = A::write_nonempty(&mut room, &list, |w, item| {
        if failed.get() {
            after.set(true);
        }
        if kani::any() {
            failed.set(true);
            return Err(io::Error::from(io::ErrorKind::InvalidData));
        }
        w.write_all(&[*item])
    });
    kani::cover!(failed.get(), "an item of the list that fails");
    kani::cover!(result.is_ok(), "a write of the list that succeeds");
    assert!(!after.get(), "no item of the list is written after one that failed");
    assert!(result.is_err() == failed.get(), "the write of the list fails exactly when an item fails");
}

/// `write` on any `L` items, into room for exactly the count and the items: the count written
/// is `L`, the items follow it in order, and each is written once.
fn writes_a_slice<A: SliceWriter, const L: usize, const B: usize>() {
    assert!(B == 1 + L && L < 253, "the table gives B as 1 + L");
    let items: [u8; L] = kani::any();
    let calls = Cell::new(0usize);
    let mut out = [0u8; B];
    let mut room = &mut out[..];
    let result = A::write(&mut room, &items[..], |w, item| {
        calls.set(calls.get() + 1);
        w.write_all(&[*item])
    });
    let left = room.len();
    assert!(calls.get() == L, "each item of the slice is written once");
    assert!(result.is_ok(), "the slice is written");
    assert!(left == 0, "the count and the items of the slice fill the room");
    assert!(out[0] as usize == L, "the count written is the number of items");
    let i: usize = kani::any();
    kani::assume(i < L);
    assert!(out[1 + i] == items[i], "item i of the slice follows the count");
}

/// `write_nonempty` on any head and any tail of `TL` items, into room for exactly the count and
/// the items: the count written is `TL + 1`, then the head, then the tail in order, each once.
fn writes_a_nonempty_list<A: NonEmptyWriter, const TL: usize, const B: usize>() {
    assert!(B == 2 + TL && TL < 252, "the table gives B as 2 + TL");
    let head: u8 = kani::any();
    let tail: [u8; TL] = kani::any();
    let list = NonEmpty { head, tail: tail.to_vec() };
    let calls = Cell::new(0usize);
    let mut out = [0u8; B];
    let mut room = &mut out[..];
    let result = A::write_nonempty(&mut room, &list, |w, item| {
        calls.set(calls.get() + 1);
        w.write_all(&[*item])
    });
    let left = room.len();
    assert!(calls.get() == TL + 1, "the head and each item of the tail are written once");
    assert!(result.is_ok(), "the non-empty list is written");
    assert!(left == 0, "the count, the head and the tail fill the room");
    assert!(out[0] as usize == TL + 1, "the count written is the head and the tail");
    assert!(out[1] == head, "the head follows the count");
    let i: usize = kani::any();
    kani::assume(i < TL);
    assert!(out[2 + i] == tail[i], "tail item i follows the head");
}

/// A writer with room for `B` bytes that takes one byte for each call of `write`. A writer
/// that takes all it is given would not tell `write_all` from a single call of `write`.
struct OneAtATime<const B: usize> {
    out: [u8; B],
    at: usize,
}

impl<const B: usize> Write for OneAtATime<B> {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        if buf.is_empty() || self.at >= B {
            return Ok(0);
        }
        self.out[self.at] = buf[0];
        self.at += 1;
        Ok(1)
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// `write_bytes` on any `L` bytes, whose count is written in `W` bytes, into room for exactly
/// `B` = `W + L`: the length's encoding is written, and then the bytes. With `ONE` the writer
/// takes one byte for each call, and otherwise it is a slice.
fn writes_bytes<A: BytesWriter, const L: usize, const W: usize, const B: usize, const ONE: bool>() {
    assert!(B == W + L, "the table gives B as W + L");
    let (want, k) = encode(L as u64);
    assert!(k == W, "the table gives W as the width of L");
    let bytes: [u8; L] = kani::any();
    let (result, out, written) = if ONE {
        let mut writer = OneAtATime::<B> { out: [0u8; B], at: 0 };
        let result = A::write_bytes(&mut writer, &bytes[..]);
        (result, writer.out, writer.at)
    } else {
        let mut out = [0u8; B];
        let mut room = &mut out[..];
        let result = A::write_bytes(&mut room, &bytes[..]);
        let left = room.len();
        (result, out, B - left)
    };
    assert!(result.is_ok(), "the bytes are written");
    assert!(written == B, "the count and the bytes fill the room");
    let i: usize = kani::any();
    kani::assume(i < W);
    assert!(out[i] == want[i], "the count written is the length's encoding");
    let j: usize = kani::any();
    kani::assume(j < L);
    assert!(out[W + j] == bytes[j], "byte j follows the count");
}

// The writers on a writer with no room, so that the count cannot be written. The limit cannot
// show an ignored error in `write_nonempty` or `write_bytes`: that takes 33 million items.
// Each claim names its function, since no two claims of this file read alike.

/// `write_sized` on two items: the write fails, and no item is written.
fn write_sized_with_no_room<A: SizedWriter, const L: usize>() {
    let items = [0u8; L];
    let calls = Cell::new(0usize);
    let mut out = [0u8; 0];
    let mut room = &mut out[..];
    let result = A::write_sized(&mut room, items.iter(), |w, item| {
        calls.set(calls.get() + 1);
        w.write_all(&[*item])
    });
    assert!(result.is_err(), "`write_sized` fails when the count cannot be written");
    assert!(calls.get() == 0, "`write_sized` writes no item after the count fails");
}

/// `write` on two items: the write fails, and no item is written.
fn write_with_no_room<A: SliceWriter, const L: usize>() {
    let items = [0u8; L];
    let calls = Cell::new(0usize);
    let mut out = [0u8; 0];
    let mut room = &mut out[..];
    let result = A::write(&mut room, &items[..], |w, item| {
        calls.set(calls.get() + 1);
        w.write_all(&[*item])
    });
    assert!(result.is_err(), "`write` fails when the count cannot be written");
    assert!(calls.get() == 0, "`write` writes no item after the count fails");
}

/// `write_nonempty` on a head and a tail of `TL` items: the write fails, and no item is written.
fn write_nonempty_with_no_room<A: NonEmptyWriter, const TL: usize>() {
    let list = NonEmpty { head: 0u8, tail: [0u8; TL].to_vec() };
    let calls = Cell::new(0usize);
    let mut out = [0u8; 0];
    let mut room = &mut out[..];
    let result = A::write_nonempty(&mut room, &list, |w, item| {
        calls.set(calls.get() + 1);
        w.write_all(&[*item])
    });
    assert!(result.is_err(), "`write_nonempty` fails when the count cannot be written");
    assert!(calls.get() == 0, "`write_nonempty` writes no item after the count fails");
}

/// `write_bytes` on `L` bytes: the write fails. With no bytes, only the count is written.
fn write_bytes_with_no_room<A: BytesWriter, const L: usize>() {
    let bytes = [0u8; L];
    let mut out = [0u8; 0];
    let mut room = &mut out[..];
    let result = A::write_bytes(&mut room, &bytes[..]);
    assert!(result.is_err(), "`write_bytes` fails when the count cannot be written");
}

/// `write_bytes` on any `L` bytes, at least one, into room for the count alone: the write fails.
fn write_bytes_with_room_for_the_count<A: BytesWriter, const L: usize>() {
    assert!(L > 0 && L < 253, "the table gives L as at least one byte, with a count of one byte");
    let bytes: [u8; L] = kani::any();
    let mut out = [0u8; 1];
    let mut room = &mut out[..];
    let result = A::write_bytes(&mut room, &bytes[..]);
    assert!(result.is_err(), "`write_bytes` fails when the bytes cannot be written");
}

// 4. The sizes.

/// `serialized_size` of any `usize` up to `MAX` is the length of its encoding in ZIP 204's table.
fn size_of_a_count<A: Sizes, const MAX: usize>() {
    let n: usize = kani::any();
    kani::assume(n <= MAX);
    assert!(A::of_count(n) == encode(n as u64).1, "the size of a count is the length of its encoding");
}

/// `serialized_size_of_u8_vec` of `L` bytes is the size of the count `L` and `L`.
fn size_of_bytes<A: Sizes, const L: usize>() {
    let bytes = [0u8; L];
    assert!(A::of_bytes(&bytes[..]) == encode(L as u64).1 + L, "the size of bytes is the count's size and the length");
}

macro_rules! checks {
    ($($name:ident = (unwind $unwind:literal $(, covers $covers:literal)? $(, fails $fails:literal)?)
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

// The sizes. Each bound on loops is the smallest the crate's own loops need, since a loose one
// cost minutes: the readers make at most three calls, and `read_bytes` fills 4096 bytes before
// its first request.
//
// The readers are checked on a count of each width, with two bytes after it. `read` is checked
// at every width, and `read_collected` and `read_collected_mut` once each, at the width that
// reaches success and the width that reaches the limit. In the crate's source `read` only calls
// `read_collected`, which only calls `read_collected_mut`; that rests on reading the source.
//
// Not checked here:
// - A read that succeeds on a count of three bytes or more. It needs 253 items, and Kani gave no
//   answer on them in 15 minutes, nor on `read_bytes` of 300 bytes in 10.
// - What `read_bytes` does after its first 4096 bytes. A check of two requests gave no answer in
//   7 minutes in three forms. The transcription's loop is proved for every count.
// - That `read_bytes` accepts each count: it is shown to at 0, 2, 3, 5000 and the limit.
// - `write_bytes` above the limit, which takes 33 million bytes.
// - Items of more than one byte, more than two bytes after a count, and the bound on calls for
//   items of at least two bytes.
// - Which error a failure returns, what a failed read leaves, and memory.
// - A `usize` of other than 64 bits.
checks! {
    read_reads_a_count_of_1_byte              = (unwind 5, covers 2)  reads_count::<ReadFn, 1, 2, 3>;
    read_reads_a_count_of_3_bytes             = (unwind 5, covers 2)  reads_count::<ReadFn, 3, 2, 5>;
    read_reads_a_count_of_5_bytes             = (unwind 5, covers 3)  reads_count::<ReadFn, 5, 2, 7>;
    read_reads_a_count_of_9_bytes             = (unwind 5, covers 2)  reads_count::<ReadFn, 9, 2, 11>;
    read_collected_reads_a_count_of_1_byte    = (unwind 5, covers 2)  reads_count::<ReadCollected, 1, 2, 3>;
    read_collected_mut_reads_a_count_of_5_bytes = (unwind 5, covers 3) reads_count::<ReadCollectedMut, 5, 2, 7>;
    read_with_any_item_and_a_count_of_1_byte  = (unwind 5, covers 2)  reads_with_any_item::<ReadFn, 1, 2, 3>;
    read_with_any_item_and_a_count_of_5_bytes = (unwind 5, covers 1)  reads_with_any_item::<ReadFn, 5, 2, 7>;
    read_bytes_reads_no_bytes                 = (unwind 5)  reads_bytes::<Crate, 0, 1, 2, 3>;
    read_bytes_reads_2_bytes                  = (unwind 5)  reads_bytes::<Crate, 2, 1, 2, 3>;
    read_bytes_fails_on_3_bytes_of_2          = (unwind 6)  reads_bytes::<Crate, 3, 1, 2, 3>;
    read_bytes_refuses_a_count_above_the_limit = (unwind 5) refuses_bytes_count::<Crate, false>;
    read_bytes_refuses_a_long_form_count      = (unwind 5)  refuses_bytes_count::<Crate, true>;
    read_bytes_first_asks_for_4096_bytes      = (unwind 4100) first_request::<Crate, 5000>;
    read_bytes_accepts_a_count_at_the_limit   = (unwind 4100) first_request::<Crate, 0x0200_0000>;
    write_sized_writes_a_length_of_1_byte     = (unwind 5, covers 1)  writes_reported_length::<Crate, 1>;
    write_sized_writes_a_length_of_3_bytes    = (unwind 5, covers 1)  writes_reported_length::<Crate, 3>;
    write_sized_writes_a_length_of_5_bytes    = (unwind 5, covers 2)  writes_reported_length::<Crate, 5>;
    write_sized_refuses_a_length_of_9_bytes   = (unwind 5, covers 1)  writes_reported_length::<Crate, 9>;
    write_sized_stops_at_a_failed_item        = (unwind 5, covers 2)  stops_at_a_failed_item::<Crate, 2, 3>;
    write_stops_at_a_failed_item              = (unwind 5, covers 2)  slice_stops_at_a_failed_item::<Crate, 2, 3>;
    write_nonempty_stops_at_a_failed_item     = (unwind 5, covers 2)  list_stops_at_a_failed_item::<Crate, 1, 3>;
    write_writes_no_items                     = (unwind 5)  writes_a_slice::<Crate, 0, 1>;
    write_writes_2_items                      = (unwind 5)  writes_a_slice::<Crate, 2, 3>;
    write_nonempty_writes_a_head              = (unwind 5)  writes_a_nonempty_list::<Crate, 0, 2>;
    write_nonempty_writes_a_head_and_2_items  = (unwind 5)  writes_a_nonempty_list::<Crate, 2, 4>;
    write_bytes_writes_no_bytes               = (unwind 5)  writes_bytes::<Crate, 0, 1, 1, true>;
    write_bytes_writes_2_bytes                = (unwind 5)  writes_bytes::<Crate, 2, 1, 3, true>;
    write_bytes_writes_300_bytes              = (unwind 5)  writes_bytes::<Crate, 300, 3, 303, false>;
    write_sized_fails_with_no_room            = (unwind 5)  write_sized_with_no_room::<Crate, 2>;
    write_fails_with_no_room                  = (unwind 5)  write_with_no_room::<Crate, 2>;
    write_nonempty_fails_with_no_room         = (unwind 5)  write_nonempty_with_no_room::<Crate, 1>;
    write_bytes_fails_with_no_room            = (unwind 5)  write_bytes_with_no_room::<Crate, 0>;
    write_bytes_fails_with_room_for_the_count = (unwind 5)  write_bytes_with_room_for_the_count::<Crate, 2>;
    serialized_size_of_any_count              = (unwind 2)  size_of_a_count::<Crate, 0xFFFF_FFFF_FFFF_FFFF>;
    serialized_size_of_no_bytes               = (unwind 2)  size_of_bytes::<Crate, 0>;
    serialized_size_of_252_bytes              = (unwind 2)  size_of_bytes::<Crate, 252>;
    serialized_size_of_253_bytes              = (unwind 2)  size_of_bytes::<Crate, 253>;
}
