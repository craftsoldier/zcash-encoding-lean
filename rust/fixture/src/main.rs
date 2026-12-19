//! Writes `Zcash/Encoding/CompactSize/Fixture.lean`: what `zcash_encoding` 0.5.1 answers on the
//! inputs below, as Lean tables, each with the theorem that the model in `Model.lean` gives the
//! same answers.

use corez::io;
use std::iter::once;
use zcash_encoding::{CompactSize, MAX_COMPACT_SIZE};

/// The `nSize`s where an answer changes. `nSize` is the name in Bitcoin's and zcashd's
/// `serialize.h` for the number a CompactSize holds.
const NSIZES: [u64; 7] = [
    0,
    252,                     // `nSize < 253`: one byte
    u8::MAX as u64,          // the largest `u8` that `read_t` returns
    u16::MAX as u64,         // `nSize <= USHRT_MAX`: three bytes
    u32::MAX as u64,         // `nSize <= UINT_MAX`: five bytes
    u64::MAX,                // the largest `nSize`
    MAX_COMPACT_SIZE as u64, // Bitcoin's `MAX_SIZE`
];

/// Other `nSize`s: one of each width whose bytes all differ, so that a wrong byte order shows,
/// and 1344, the length of an Equihash solution.
const OTHER_NSIZES: [u64; 5] = [0x7B, 0x0102, 1344, 0x0102_0304, 0x0102_0304_0506_0708];

/// Every `nSize` tried: each of `NSIZES` with the one before and after it, and the others.
fn nsizes() -> Vec<u64> {
    let mut nsizes = OTHER_NSIZES.to_vec();
    for nsize in NSIZES {
        nsizes.extend(nsize.checked_sub(1));
        nsizes.push(nsize);
        nsizes.extend(nsize.checked_add(1));
    }
    nsizes.sort();
    nsizes.dedup();
    nsizes
}

/// Every input tried: each `nSize` written in every width that holds it, cut short at every
/// byte, whole, and whole with one more byte after it.
fn inputs() -> Vec<Vec<u8>> {
    let mut inputs = vec![];
    for nsize in nsizes() {
        let mut forms: Vec<Vec<u8>> = vec![];
        if nsize <= 252 {
            forms.push(vec![nsize as u8]);
        }
        if let Ok(nsize) = u16::try_from(nsize) {
            forms.push(once(0xFD).chain(nsize.to_le_bytes()).collect());
        }
        if let Ok(nsize) = u32::try_from(nsize) {
            forms.push(once(0xFE).chain(nsize.to_le_bytes()).collect());
        }
        forms.push(once(0xFF).chain(nsize.to_le_bytes()).collect());
        for mut form in forms {
            for len in 0..=form.len() {
                inputs.push(form[..len].to_vec());
            }
            form.push(0xAA);
            inputs.push(form);
        }
    }
    inputs.sort_by_key(|input| (input.len(), input.clone()));
    inputs.dedup();
    inputs
}

/// A Lean list of bytes.
fn bytes(bs: &[u8]) -> String {
    let items: Vec<String> = bs.iter().map(|b| format!("0x{b:02X}")).collect();
    format!("[{}]", items.join(", "))
}

/// The model's name for an error kind.
fn error(e: &io::Error) -> &'static str {
    match e.kind() {
        io::ErrorKind::UnexpectedEof => ".unexpectedEof",
        io::ErrorKind::InvalidInput => ".invalidInput",
        kind => panic!("an error kind the model does not have: {kind:?}"),
    }
}

/// The table `lean` of a reader's answers on every input, and the theorem that the
/// Lean function `model`, whose values have the Lean type `value`, gives the same answers.
fn reader<T: Into<u64>>(
    rust: &str,
    lean: &str,
    value: &str,
    model: &str,
    read: impl Fn(&mut &[u8]) -> io::Result<T>,
) {
    println!("\n/-- What `CompactSize::{rust}` answers on each boundary input. -/");
    println!("def {lean} : List (List UInt8 × Except Model.Error ({value} × List UInt8)) := [");
    let cases: Vec<String> = inputs()
        .iter()
        .map(|input| {
            let mut rest = &input[..];
            match read(&mut rest) {
                Ok(n) => format!(
                    "  ({}, .ok ({:#X}, {}))",
                    bytes(input),
                    n.into(),
                    bytes(rest)
                ),
                Err(e) => format!("  ({}, .error {})", bytes(input), error(&e)),
            }
        })
        .collect();
    println!("{}\n]", cases.join(",\n"));
    println!("\n/-- On each boundary input, `{model}` gives what the crate gave. -/");
    println!("theorem {lean}_eq : ∀ a ∈ {lean}, {model} a.1 = a.2 := by");
    println!("  decide +kernel");
}

/// `reader` for `read_t` at the unsigned type `T` of `bits` bits.
fn reader_t<T: Into<u64> + TryFrom<u64>>(bits: u32) {
    reader(
        &format!("read_t::<u{bits}>"),
        &format!("readT{bits}"),
        &format!("Fin (2^{bits})"),
        &format!("Model.readT (Model.tryFromUnsigned {bits})"),
        |r| CompactSize::read_t::<_, T>(r),
    );
}

/// The table `lean` of a writer's answers on every `nSize`, written into an empty
/// buffer, and the theorem that the model's function of the same name gives the same answers.
fn writer(rust: &str, lean: &str, write: impl Fn(&mut Vec<u8>, u64) -> io::Result<()>) {
    println!("\n/-- What `CompactSize::{rust}` answers on each boundary value. -/");
    println!("def {lean} : List (UInt64 × Except Model.Error (Unit × List UInt8)) := [");
    let cases: Vec<String> = nsizes()
        .iter()
        .map(|&nsize| {
            let mut written = vec![];
            match write(&mut written, nsize) {
                Ok(()) => format!("  ({nsize:#X}, .ok ((), {}))", bytes(&written)),
                Err(e) => format!("  ({nsize:#X}, .error {})", error(&e)),
            }
        })
        .collect();
    println!("{}\n]", cases.join(",\n"));
    println!("\n/-- On each boundary value, `Model.{lean}` gives what the crate gave. -/");
    println!("theorem {lean}_eq : ∀ a ∈ {lean}, Model.{lean} a.1 [] = a.2 := by");
    println!("  decide +kernel");
}

fn main() {
    println!("-- Generated from `zcash_encoding` 0.5.1 by `rust/fixture`. Do not edit by hand.");
    println!("import Zcash.Encoding.CompactSize.Model");
    println!("\nderiving instance DecidableEq for Except");
    println!("\nnamespace Zcash.Encoding.CompactSize.Fixture");
    reader(
        "read_unbounded",
        "readUnbounded",
        "UInt64",
        "Model.readUnbounded",
        |r| CompactSize::read_unbounded(r),
    );
    reader("read", "read", "UInt64", "Model.read", |r| {
        CompactSize::read(r)
    });
    reader_t::<u8>(8);
    reader_t::<u16>(16);
    reader_t::<u32>(32);
    reader_t::<u64>(64);
    writer("write_unbounded", "writeUnbounded", |w, n| {
        CompactSize::write_unbounded(w, n)
    });
    // `write` takes a `usize`, so its table covers every `nSize` only where `usize` has 64
    // bits.
    writer("write", "write", |w, n| {
        CompactSize::write(w, usize::try_from(n).expect("a 64-bit `usize`"))
    });
    println!("\nend Zcash.Encoding.CompactSize.Fixture");
}
