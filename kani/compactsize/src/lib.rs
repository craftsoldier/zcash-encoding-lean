//! Kani checks of the five CompactSize functions of `zcash_encoding` 0.5.1 against ZIP 204's
//! table. Each check is the statement Lean proves of the model in
//! `Zcash.Encoding.CompactSize.Model`.
#![cfg(kani)]

use corez::io;
use zcash_encoding::CompactSize;

/// ZIP 204's table: the encoding of `n`, and its length. Written from the ZIP, not the crate.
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

/// The limit of `read` and `write`, as a number, not taken from the crate.
const LIMIT: u64 = 0x0200_0000;

/// The longest input. No function here reads more than 9 bytes.
const N: usize = 12;

type Reader = fn(&mut &[u8]) -> io::Result<u64>;
type Writer = fn(&mut &mut [u8], u64) -> io::Result<()>;

/// On any input of up to `N` bytes: what `read` accepts is `encode n`, for an `n` up to `max`.
fn accepts_only_encodings(read: Reader, max: u64) {
    let buf: [u8; N] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= N);
    let input = &buf[..len];
    let mut rest = input;
    if let Ok(n) = read(&mut rest) {
        let consumed = input.len() - rest.len();
        let (enc, enc_len) = encode(n);
        assert!(n <= max, "an accepted value is at most max");
        assert!(
            consumed == enc_len,
            "the bytes consumed have the length of encode n"
        );
        assert!(
            input[..consumed] == enc[..enc_len],
            "the bytes consumed are encode n"
        );
    }
}

/// On `encode n` followed by any bytes, up to `N` in all: `read` gives `n` and stops after
/// `encode n` when `n` is up to `max`, and fails when it is above.
fn accepts_every_encoding(read: Reader, max: u64) {
    let n: u64 = kani::any();
    let tail: [u8; N] = kani::any();
    let tail_len: usize = kani::any();
    let (enc, enc_len) = encode(n);
    kani::assume(tail_len <= N - enc_len);
    let mut buf = [0u8; N];
    buf[..enc_len].copy_from_slice(&enc[..enc_len]);
    buf[enc_len..enc_len + tail_len].copy_from_slice(&tail[..tail_len]);
    let input = &buf[..enc_len + tail_len];
    let mut rest = input;
    let result = read(&mut rest);
    if n <= max {
        assert!(
            matches!(result, Ok(v) if v == n),
            "encode n reads back as n"
        );
        assert!(
            input.len() - rest.len() == enc_len,
            "exactly encode n is consumed"
        );
    } else {
        assert!(result.is_err(), "a value above max is rejected");
    }
}

/// For any `n`, into a buffer with room: `write` writes `encode n` when `n` is up to `max`,
/// and fails without writing when it is above.
fn writes_the_encoding(write: Writer, max: u64) {
    let n: u64 = kani::any();
    let mut out = [0u8; N];
    let mut room = &mut out[..];
    let result = write(&mut room, n);
    let written = N - room.len();
    if n <= max {
        let (enc, enc_len) = encode(n);
        assert!(result.is_ok(), "a value up to max is written");
        assert!(
            written == enc_len,
            "the bytes written have the length of encode n"
        );
        assert!(
            out[..written] == enc[..enc_len],
            "the bytes written are encode n"
        );
    } else {
        assert!(result.is_err(), "a value above max is refused");
        assert!(written == 0, "and nothing is written");
    }
}

// The five functions, as readers and writers of a `u64`.

fn read_unbounded(r: &mut &[u8]) -> io::Result<u64> {
    CompactSize::read_unbounded(r)
}

fn read(r: &mut &[u8]) -> io::Result<u64> {
    CompactSize::read(r)
}

fn read_t_u8(r: &mut &[u8]) -> io::Result<u64> {
    CompactSize::read_t::<_, u8>(r).map(u64::from)
}

fn read_t_u16(r: &mut &[u8]) -> io::Result<u64> {
    CompactSize::read_t::<_, u16>(r).map(u64::from)
}

fn read_t_u32(r: &mut &[u8]) -> io::Result<u64> {
    CompactSize::read_t::<_, u32>(r).map(u64::from)
}

fn read_t_usize(r: &mut &[u8]) -> io::Result<u64> {
    CompactSize::read_t::<_, usize>(r).map(|v| v as u64)
}

fn write_unbounded(w: &mut &mut [u8], n: u64) -> io::Result<()> {
    CompactSize::write_unbounded(w, n)
}

/// `write` takes a `usize`, which holds every `u64` on the 64-bit target Kani checks.
fn write(w: &mut &mut [u8], n: u64) -> io::Result<()> {
    CompactSize::write(w, n as usize)
}

macro_rules! checks {
    ($($name:ident = $check:ident($function:ident, $max:expr);)*) => {
        $(
            #[kani::proof]
            #[kani::unwind(13)]
            fn $name() {
                $check($function, $max);
            }
        )*
    };
}

// `max` is the largest value the function may accept: the limit, or the target type's largest
// value when that is smaller.
checks! {
    read_unbounded_accepts_only_encodings = accepts_only_encodings(read_unbounded, u64::MAX);
    read_unbounded_accepts_every_encoding = accepts_every_encoding(read_unbounded, u64::MAX);
    read_accepts_only_encodings           = accepts_only_encodings(read, LIMIT);
    read_accepts_every_encoding           = accepts_every_encoding(read, LIMIT);
    read_t_u8_accepts_only_encodings      = accepts_only_encodings(read_t_u8, u8::MAX as u64);
    read_t_u8_accepts_every_encoding      = accepts_every_encoding(read_t_u8, u8::MAX as u64);
    read_t_u16_accepts_only_encodings     = accepts_only_encodings(read_t_u16, u16::MAX as u64);
    read_t_u16_accepts_every_encoding     = accepts_every_encoding(read_t_u16, u16::MAX as u64);
    read_t_u32_accepts_only_encodings     = accepts_only_encodings(read_t_u32, LIMIT);
    read_t_u32_accepts_every_encoding     = accepts_every_encoding(read_t_u32, LIMIT);
    read_t_usize_accepts_only_encodings   = accepts_only_encodings(read_t_usize, LIMIT);
    read_t_usize_accepts_every_encoding   = accepts_every_encoding(read_t_usize, LIMIT);
    write_unbounded_writes_the_encoding   = writes_the_encoding(write_unbounded, u64::MAX);
    write_writes_the_encoding             = writes_the_encoding(write, LIMIT);
}
