//! Writes half of `Zcash/Encoding/Array/Fixture.lean`: what `zcash_encoding` 0.5.1 answers for
//! `Array`'s four functions on the inputs below, as Lean tables, each with the theorems that the
//! transcription in `Array/Model.lean` gives the same answers.
//!
//! The two builds of the crate answer differently after a failure, so the file has a section for
//! each. Built without `std`, this prints the head of the file and the section for `corez`;
//! built with `std`, the section for the standard library and the end of the file. The file is
//! the two outputs joined.

use corez::io::{self, Read, Write};
use zcash_encoding::Array;

// The theorems take a count as a `usize` of 64 bits.
const _: () = assert!(usize::BITS == 64);

/// The versions the file names: of `zcash_encoding`, of `corez`, and of Rust with its standard
/// library. Each is written once, here, and `versions` checks each against what was built.
macro_rules! zcash_encoding {
    () => {
        "0.5.1"
    };
}
macro_rules! corez {
    () => {
        "0.1.1"
    };
}
macro_rules! rust {
    () => {
        "1.98.0"
    };
}

/// Stops unless the versions built are the versions the file names. `Cargo.toml` and
/// `rust-toolchain.toml` pin them, and the text below names them, and nothing else ties the two:
/// other versions give the same tables, so the comparison with the committed file would pass.
///
/// The two crates are read from the lock file that Cargo built from. Rust is read from the
/// toolchain that `rustup` chose for the compiler, so a build without `rustup` does not compile.
fn versions() {
    let lock: Vec<&str> = include_str!("../../Cargo.lock").lines().collect();
    for (name, version) in [("zcash_encoding", zcash_encoding!()), ("corez", corez!())] {
        let locked: Vec<&str> = lock
            .windows(2)
            .filter(|pair| pair[0] == format!("name = \"{name}\""))
            .map(|pair| pair[1])
            .collect();
        assert_eq!(
            locked,
            [format!("version = \"{version}\"")],
            "the file names `{name}` {version}, and the lock file has another"
        );
    }
    let toolchain = env!(
        "RUSTUP_TOOLCHAIN",
        "built without `rustup`, so the version of Rust is not known"
    );
    assert!(
        toolchain.starts_with(concat!(rust!(), "-")),
        "the file names Rust {}, and the toolchain built with is `{toolchain}`",
        rust!()
    );
}

/// The section this build writes, and the model's name for the library it used.
const SECTION: (&str, &str) = if cfg!(feature = "std") {
    ("Std", ".std")
} else {
    ("Corez", ".corez")
};

/// The head of the file: what is compared, what a row of each table is, and the Lean of the item
/// reader `refusing` and of the item writers `refusing_write` and `write_all` on a fixed block.
/// For the fixed block, `corez` returns the error before it writes, and the standard library's
/// `write_all` calls `write`, at line 431, which writes what fits.
const HEAD: &str = concat!(
    "-- Generated from `zcash_encoding` ",
    zcash_encoding!(),
    r#" by `rust/fixture`. Do not edit by hand.
import Zcash.Encoding.Array.Model

/-!
# What the crate answers for `Array`, and the transcription checked against it

Each table holds inputs and what `zcash_encoding` "#,
    zcash_encoding!(),
    r#" answered for them. Each theorem says
that the transcription in `Array/Model.lean` gives the same answer on every row of its table.

`Array` reads and writes a list of items and leaves one item to its caller. An item reader is
the function a caller gives to read one item, and an item writer the function to write one.

The crate was run twice, built without `std` and built with it, and each build has a section.

What is compared: whether a call failed, the items read or the bytes written, and the bytes or
the room left. The kind of an error is compared in `readRefusing`, `writeRefusing` and
`writeFixed`. In `reads` the transcription has one kind of error, and the program that
generates the tables stops if the crate gives any other.

Every read is from a byte slice `&[u8]` and collects the items into a `Vec`, and every write
takes its items from a slice. No item reader or item writer keeps anything between its calls.

Only the inputs in the tables are compared.
-/

namespace Zcash.Encoding.Array.Fixture

-- The theorems compare answers, and an answer holds an `Except`.
deriving instance DecidableEq for Except

/-- A read of items of a fixed size: the count, the size of an item, the bytes given, and what
the crate answered, which is the items or the kind of error, with the bytes left. The count is
a `usize`, which has 64 bits where the tables were generated. -/
structure Read where
  count : Nat
  size : Nat
  bytes : List UInt8
  answer : Except Model.Error (List (List UInt8)) × List UInt8

/-- A reader's answer with each item written as a list of bytes, the way a row records it. The
error and the bytes left are unchanged. -/
def asLists {k : Nat} (answer : Except Model.Error (List (Vector UInt8 k)) × List UInt8) :
    Except Model.Error (List (List UInt8)) × List UInt8 :=
  (answer.1.map (List.map Vector.toList), answer.2)

/-- The kinds of error that the item readers and item writers below give. -/
inductive Kind where
  | unexpectedEof
  | invalidInput
  | writeZero
deriving DecidableEq

/-- An item reader with two ways to fail, the same as `refusing` in the program that generates
the tables: one byte, refused as invalid input when it is `0xFF`, with the byte taken. A
refused byte can have bytes after it, so a reader that went on after a failure would show.
A failed read of one byte leaves no bytes in either library, so `io` changes no answer here:
of the tables of reads, `reads` alone tells the two libraries apart. -/
def refusing (io : Model.Io) : Model.Step (List UInt8) Kind UInt8 := fun bytes =>
  match Model.readExact io 1 bytes with
  | (.ok item, rest) =>
    if item[0] = 0xFF then (.error .invalidInput, rest) else (.ok item[0], rest)
  | (.error _, rest) => (.error .unexpectedEof, rest)

/-- A read with `refusing` as the item reader: the count, the bytes given, and what the crate
answered, which is the items or the kind of error, with the bytes left. -/
structure ReadRefusing where
  count : Nat
  bytes : List UInt8
  answer : Except Kind (List UInt8) × List UInt8

/-- A write into a `Vec<u8>`: the bytes it held, the items, and what the crate answered, with
the bytes the `Vec<u8>` holds afterwards. -/
structure Write where
  held : List UInt8
  items : List (List UInt8)
  answer : Except Model.Error Unit × List UInt8

/-- An item writer that can fail on a `Vec<u8>`, the same as `refusing_write` in the program
that generates the tables: the item is written, then refused as invalid input when it is
`[0xFF]`, and with the kind `WriteZero` when it is `[0xFE]`. A refused item can have items
after it, so a writer that went on after a failure would show. Two items of a list can be
refused with different kinds, so a writer that returned a later error would show. -/
def refusingWrite (item : List UInt8) : Model.Step (List UInt8) Kind Unit := fun out =>
  match Model.writeAll item out with
  | (_, out') =>
    if item = [0xFF] then (.error .invalidInput, out')
    else if item = [0xFE] then (.error .writeZero, out')
    else (.ok (), out')

/-- A write with `refusingWrite` into a `Vec<u8>` that holds `[9]`: the items, and what the
crate answered, which is nothing or the kind of error, with the bytes the `Vec<u8>` holds
afterwards. -/
structure WriteRefusing where
  items : List (List UInt8)
  answer : Except Kind Unit × List UInt8

/-- `write_all` on a fixed block `&mut [u8]`, the item writer of the `writeFixed` tables. The
state is the bytes written and the room left. An item that fits is appended, and one that does
not fit is a `WriteZero` error: `corez` "#,
    corez!(),
    r#" `src/io/impls.rs:108-116` writes none of the
item, and Rust "#,
    rust!(),
    r#" `std/src/io/impls.rs:458-460` writes as much of it as fits. The definition
is here until the library's functions have a file of their own. -/
def writeAllFixed (io : Model.Io) (item : List UInt8) :
    Model.Step (List UInt8 × Nat) Kind Unit := fun (written, room) =>
  if item.length ≤ room then (.ok (), (written ++ item, room - item.length))
  else
    (.error .writeZero,
      match io with
      | .corez => (written, room)
      | .std => (written ++ item.take room, 0))

/-- A write into a fixed block `&mut [u8]`: the items, the room in the block, and what the
crate answered, which is nothing or the kind of error, with the bytes written and the room
left. -/
structure WriteFixed where
  items : List (List UInt8)
  room : Nat
  answer : Except Kind Unit × List UInt8 × Nat

/-! ## The crate built without `std`, which reads and writes through `corez` -/"#
);

/// A Lean doc comment holding `text`, with lines of at most 100 characters.
fn doc(text: &str) -> String {
    let mut lines = vec![String::from("/--")];
    for word in text.split_whitespace().chain(["-/"]) {
        let line = lines.last_mut().expect("a first line");
        if line.len() + 1 + word.len() <= 100 {
            line.push(' ');
            line.push_str(word);
        } else {
            lines.push(word.to_string());
        }
    }
    lines.join("\n")
}

fn bytes(b: &[u8]) -> String {
    format!("{b:?}")
}

fn items(v: &[Vec<u8>]) -> String {
    let items: Vec<String> = v.iter().map(|i| bytes(i)).collect();
    format!("[{}]", items.join(", "))
}

/// `len` bytes that each differ from the one before, so that an item in the wrong place shows.
fn data(len: usize) -> Vec<u8> {
    (0..len).map(|i| (i % 251 + 1) as u8).collect()
}

/// `read_exact` for an item of `k` bytes.
fn exact<R: Read>(r: &mut R, k: usize) -> io::Result<Vec<u8>> {
    let mut item = vec![0u8; k];
    r.read_exact(&mut item)?;
    Ok(item)
}

/// An item reader with two ways to fail: one byte, refused as invalid input when it is `0xFF`.
/// A refused byte can have bytes after it, so a reader that went on after a failure would show.
fn refusing<R: Read>(r: &mut R) -> io::Result<u8> {
    let mut byte = [0u8; 1];
    r.read_exact(&mut byte)?;
    if byte[0] == 0xFF {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "refused"));
    }
    Ok(byte[0])
}

/// An item writer that can fail on a `Vec<u8>`: the item is written, then refused as invalid
/// input when it is `[0xFF]`, and with the kind `WriteZero` when it is `[0xFE]`. A refused
/// item can have items after it, so a writer that went on after a failure would show. Two items
/// of a list can be refused with different kinds, so a writer that returned a later error would
/// show.
fn refusing_write<W: Write>(w: &mut W, item: &[u8]) -> io::Result<()> {
    w.write_all(item)?;
    if item == [0xFF] {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "refused"));
    }
    if item == [0xFE] {
        return Err(io::Error::new(io::ErrorKind::WriteZero, "refused"));
    }
    Ok(())
}

/// Every read tried with `exact`: a count, the size of an item, and the number of bytes given.
///
/// Items of 0, 1, 2 and 3 bytes at counts 0 to 3, with the bytes cut short at every byte,
/// whole, and whole with one more byte after them. So there is a row where the first item, each
/// later item and the last item cannot be read, one where the bytes are exactly enough, and one
/// where a byte is left.
///
/// Items of 64 and 192 bytes, the sizes of a Sapling signature and proof, at counts 0 to 2:
/// exactly enough bytes, one more, and for a count above 0 one too few.
///
/// Nine items of 1 byte, which the `Vec` of items grows twice to hold. Counts that 8, 16 and 32
/// bits cannot hold, the count with only the top bit set, and the largest count, each with one
/// byte given, so that the second item cannot be read. A count cut to 8, 16 or 32 bits would
/// show. The count with only the top bit set is 0 when cut to any fewer bits, and negative when
/// read as signed, so either would show as a read of no items.
///
/// Two items holding the bytes 0 and 255, which `data` never gives.
fn reads() -> Vec<(usize, usize, Vec<u8>)> {
    let mut reads = vec![];
    for k in 0..=3usize {
        for n in 0..=3usize {
            for len in 0..=n * k + 1 {
                reads.push((n, k, data(len)));
            }
        }
    }
    for k in [64usize, 192] {
        for n in 0..=2usize {
            let whole = n * k;
            reads.extend(whole.checked_sub(1).map(|len| (n, k, data(len))));
            reads.push((n, k, data(whole)));
            reads.push((n, k, data(whole + 1)));
        }
    }
    reads.push((9, 1, data(9)));
    for n in [1 << 8, 1 << 16, 1 << 32, 1 << 63, usize::MAX] {
        reads.push((n, 1, data(1)));
    }
    reads.push((2, 1, vec![0, 255]));
    reads
}

/// Every read tried with `refusing`: a count of 0 to 3, and none to one more byte than the count,
/// with no byte refused and with each byte in turn refused.
fn refusing_reads() -> Vec<(usize, Vec<u8>)> {
    let mut reads = vec![];
    for n in 0..=3usize {
        for len in 0..=n + 1 {
            reads.push((n, data(len)));
            for at in 0..len {
                let mut input = data(len);
                input[at] = 0xFF;
                reads.push((n, input));
            }
        }
    }
    reads
}

/// Every list written with `refusing_write`: 1 to 3 items of 1 byte, with each in turn refused.
/// Then 2 and 3 items with each two refused, one with each kind, in both orders: the error
/// returned must be the first item's, and with one kind a later item's would look the same.
fn refusing_writes() -> Vec<Vec<Vec<u8>>> {
    let whole = |n: usize| -> Vec<Vec<u8>> { data(n).iter().map(|&b| vec![b]).collect() };
    let mut lists = vec![];
    for n in 1..=3usize {
        for at in 0..n {
            let mut list = whole(n);
            list[at] = vec![0xFF];
            lists.push(list);
        }
    }
    for n in 2..=3usize {
        for first in 0..n {
            for second in first + 1..n {
                for (a, b) in [(0xFF, 0xFE), (0xFE, 0xFF)] {
                    let mut list = whole(n);
                    list[first] = vec![a];
                    list[second] = vec![b];
                    lists.push(list);
                }
            }
        }
    }
    lists
}

/// Every list of items written, each once: 0 to 3 items of 0 to 3 bytes, and two Sapling
/// signatures.
fn lists() -> Vec<Vec<Vec<u8>>> {
    let list = |n: usize, k: usize| -> Vec<Vec<u8>> {
        let all = data(n * k);
        (0..n).map(|i| all[i * k..(i + 1) * k].to_vec()).collect()
    };
    let mut lists = vec![];
    for k in 0..=3usize {
        for n in 0..=3usize {
            // No items of `k` bytes is the same list for every `k`.
            if !lists.contains(&list(n, k)) {
                lists.push(list(n, k));
            }
        }
    }
    lists.push(list(2, 64));
    lists
}

/// Every write into a `Vec<u8>`: the bytes it holds, and the items.
///
/// Each list of `lists` into a `Vec<u8>` that holds one byte, so that writing in front of it
/// shows. Two lists into an empty `Vec<u8>`, the first with nothing to write. An item with the
/// bytes 0 and 255, which `data` never gives.
fn writes() -> Vec<(Vec<u8>, Vec<Vec<u8>>)> {
    let mut writes: Vec<_> = lists().into_iter().map(|list| (vec![9], list)).collect();
    writes.push((vec![], vec![vec![]]));
    writes.push((vec![], vec![vec![1, 2], vec![3, 4]]));
    writes.push((vec![9], vec![vec![0, 255]]));
    writes
}

/// One table for the three readers: each is run on every input, and the three answers must be
/// the same row.
fn readers() {
    let io = SECTION.1;
    println!("\n/-- What `Array::read`, `Array::read_collected` and `Array::read_collected_mut` each answer");
    println!("with `read_exact` as the item reader. The three gave the same answer on every row where the");
    println!("table was generated. -/");
    println!("def reads : List Read := [");
    let mut rows = vec![];
    for (n, k, input) in reads() {
        let row = |which: usize| {
            let mut rest = &input[..];
            let result: io::Result<Vec<Vec<u8>>> = match which {
                0 => Array::read(&mut rest, n, |r| exact(r, k)),
                1 => Array::read_collected(&mut rest, n, |r| exact(r, k)),
                _ => Array::read_collected_mut(&mut rest, n, |r| exact(r, k)),
            };
            let answer = match result {
                Ok(v) => format!(".ok {}", items(&v)),
                Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => {
                    ".error .unexpectedEof".into()
                }
                Err(e) => panic!("a kind of error `exact` does not give: {e:?}"),
            };
            format!(
                "  {{ count := {n}, size := {k}, bytes := {}, answer := ({answer}, {}) }}",
                bytes(&input),
                bytes(rest)
            )
        };
        let read = row(0);
        assert_eq!(read, row(1), "`read_collected` answers differently");
        assert_eq!(read, row(2), "`read_collected_mut` answers differently");
        rows.push(read);
    }
    println!("{}\n]", rows.join(",\n"));
    for (lean, model) in [
        ("read", "Model.read"),
        ("readCollected", "Model.readCollected id"),
        ("readCollectedMut", "Model.readCollectedMut id"),
    ] {
        println!(
            "\n{}",
            doc(&format!(
                "On each row, `{model}` with `Model.readExact {io}` gives what the crate gave, \
                 each item as a list."
            ))
        );
        println!("theorem {lean}_eq : ∀ r ∈ reads,");
        println!("    asLists ({model} (Fin.ofNat (2^64) r.count) (Model.readExact {io} r.size)");
        println!("      r.bytes) = r.answer := by");
        println!("  decide +kernel");
    }
}

fn main() {
    versions();
    let (section, io) = SECTION;
    if section == "Corez" {
        println!("{HEAD}");
    } else {
        println!("\n/-! ## The crate built with `std`, which reads and writes through the standard library -/");
    }
    println!("\nnamespace {section}");

    readers();

    // Each reader is run, and not `Array::read` alone: after a failure of `exact` a further call
    // fails again and takes nothing, so the table above cannot show a reader that went on.
    println!("\n/-- What `Array::read`, `Array::read_collected` and `Array::read_collected_mut` each answer");
    println!(
        "with `refusing` as the item reader. The three gave the same answer on every row where the"
    );
    println!("table was generated. -/");
    println!("def readRefusing : List ReadRefusing := [");
    let mut rows = vec![];
    for (n, input) in refusing_reads() {
        let row = |which: usize| {
            let mut rest = &input[..];
            let result: io::Result<Vec<u8>> = match which {
                0 => Array::read(&mut rest, n, refusing),
                1 => Array::read_collected(&mut rest, n, refusing),
                _ => Array::read_collected_mut(&mut rest, n, refusing),
            };
            let answer = match result {
                Ok(v) => format!(".ok {}", bytes(&v)),
                Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => {
                    ".error .unexpectedEof".into()
                }
                Err(e) if e.kind() == io::ErrorKind::InvalidInput => ".error .invalidInput".into(),
                Err(e) => panic!("a kind of error `refusing` does not give: {e:?}"),
            };
            format!(
                "  {{ count := {n}, bytes := {}, answer := ({answer}, {}) }}",
                bytes(&input),
                bytes(rest)
            )
        };
        let read = row(0);
        assert_eq!(read, row(1), "`read_collected` answers differently");
        assert_eq!(read, row(2), "`read_collected_mut` answers differently");
        rows.push(read);
    }
    println!("{}\n]", rows.join(",\n"));
    for (lean, model) in [
        ("readRefusing", "Model.read"),
        ("readCollectedRefusing", "Model.readCollected id"),
        ("readCollectedMutRefusing", "Model.readCollectedMut id"),
    ] {
        println!("\n/-- On each row, `{model}` with `refusing {io}` gives what the crate gave. -/");
        println!("theorem {lean}_eq : ∀ r ∈ readRefusing,");
        println!("    {model} (Fin.ofNat (2^64) r.count) (refusing {io}) r.bytes = r.answer := by");
        println!("  decide +kernel");
    }

    println!("\n/-- What `Array::write` answers when the writer is a `Vec<u8>`. -/");
    println!("def write : List Write := [");
    let mut rows = vec![];
    for (held, list) in writes() {
        let mut out = held.clone();
        let answer = match Array::write(&mut out, list.iter(), |w, item| w.write_all(item)) {
            Ok(()) => ".ok ()",
            Err(e) => panic!("a write into a `Vec<u8>` failed: {e:?}"),
        };
        rows.push(format!(
            "  {{ held := {}, items := {}, answer := ({answer}, {}) }}",
            bytes(&held),
            items(&list),
            bytes(&out)
        ));
    }
    println!("{}\n]", rows.join(",\n"));
    println!(
        "\n/-- On each row, `Model.write` with `Model.writeAll` gives what the crate gave. -/"
    );
    println!("theorem write_eq : ∀ r ∈ write,");
    println!("    Model.write r.items Model.writeAll r.held = r.answer := by");
    println!("  decide +kernel");

    println!("\n/-- What `Array::write` answers with `refusing_write` as the item writer, when the writer is");
    println!("a `Vec<u8>` holding `[9]`. -/");
    println!("def writeRefusing : List WriteRefusing := [");
    let mut rows = vec![];
    for list in refusing_writes() {
        let mut out: Vec<u8> = vec![9];
        let answer = match Array::write(&mut out, list.iter(), |w, item| refusing_write(w, item)) {
            Ok(()) => ".ok ()",
            Err(e) if e.kind() == io::ErrorKind::InvalidInput => ".error .invalidInput",
            Err(e) if e.kind() == io::ErrorKind::WriteZero => ".error .writeZero",
            Err(e) => panic!("a kind of error `refusing_write` does not give: {e:?}"),
        };
        rows.push(format!(
            "  {{ items := {}, answer := ({answer}, {}) }}",
            items(&list),
            bytes(&out)
        ));
    }
    println!("{}\n]", rows.join(",\n"));
    println!("\n/-- On each row, `Model.write` with `refusingWrite` gives what the crate gave. -/");
    println!("theorem writeRefusing_eq : ∀ r ∈ writeRefusing,");
    println!("    Model.write r.items refusingWrite [9] = r.answer := by");
    println!("  decide +kernel");

    // A fixed block with room for every number of bytes from none to one more than the items
    // need, so that each item in turn is the one that does not fit. For the two signatures: one
    // byte too little for the first, one too little for the second, exactly enough, and one more.
    // A row holds the bytes before the writer's place and not the rest of the block. No item has
    // a zero byte, so the rest is checked here to be zero still: a failed write put nothing there.
    println!("\n/-- What `Array::write` answers when the writer is a fixed block `&mut [u8]`. -/");
    println!("def writeFixed : List WriteFixed := [");
    let mut rows = vec![];
    for list in lists() {
        let need: usize = list.iter().map(|item| item.len()).sum();
        let rooms: Vec<usize> = if need > 16 {
            vec![list[0].len() - 1, need - 1, need, need + 1]
        } else {
            (0..=need + 1).collect()
        };
        for room in rooms {
            let mut block = vec![0u8; room];
            let mut writer = &mut block[..];
            let answer = match Array::write(&mut writer, list.iter(), |w, item| w.write_all(item)) {
                Ok(()) => ".ok ()",
                Err(e) if e.kind() == io::ErrorKind::WriteZero => ".error .writeZero",
                Err(e) => panic!("a kind of error a fixed block does not give: {e:?}"),
            };
            let left = writer.len();
            assert!(
                block[room - left..].iter().all(|&b| b == 0),
                "bytes were written past the writer's place"
            );
            rows.push(format!(
                "  {{ items := {}, room := {room}, answer := ({answer}, ({}, {left})) }}",
                items(&list),
                bytes(&block[..room - left])
            ));
        }
    }
    println!("{}\n]", rows.join(",\n"));
    println!(
        "\n/-- On each row, `Model.write` with `writeAllFixed {io}` gives what the crate gave. -/"
    );
    println!("theorem writeFixed_eq : ∀ r ∈ writeFixed,");
    println!("    Model.write r.items (writeAllFixed {io}) ([], r.room) = r.answer := by");
    println!("  decide +kernel");

    println!("\nend {section}");
    if section == "Std" {
        println!("\nend Zcash.Encoding.Array.Fixture");
    }
}
