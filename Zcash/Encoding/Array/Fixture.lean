-- Generated from `zcash_encoding` 0.5.1 by `rust/fixture`. Do not edit by hand.
import Zcash.Encoding.Array.Model

/-!
# What the crate answers for `Array`, and the transcription checked against it

Each table holds inputs and what `zcash_encoding` 0.5.1 answered for them. Each theorem says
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
not fit is a `WriteZero` error: `corez` 0.1.1 `src/io/impls.rs:108-116` writes none of the
item, and Rust 1.98.0 `std/src/io/impls.rs:458-460` writes as much of it as fits. The definition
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

/-! ## The crate built without `std`, which reads and writes through `corez` -/

namespace Corez

/-- What `Array::read`, `Array::read_collected` and `Array::read_collected_mut` each answer
with `read_exact` as the item reader. The three gave the same answer on every row where the
table was generated. -/
def reads : List Read := [
  { count := 0, size := 0, bytes := [], answer := (.ok [], []) },
  { count := 0, size := 0, bytes := [1], answer := (.ok [], [1]) },
  { count := 1, size := 0, bytes := [], answer := (.ok [[]], []) },
  { count := 1, size := 0, bytes := [1], answer := (.ok [[]], [1]) },
  { count := 2, size := 0, bytes := [], answer := (.ok [[], []], []) },
  { count := 2, size := 0, bytes := [1], answer := (.ok [[], []], [1]) },
  { count := 3, size := 0, bytes := [], answer := (.ok [[], [], []], []) },
  { count := 3, size := 0, bytes := [1], answer := (.ok [[], [], []], [1]) },
  { count := 0, size := 1, bytes := [], answer := (.ok [], []) },
  { count := 0, size := 1, bytes := [1], answer := (.ok [], [1]) },
  { count := 1, size := 1, bytes := [], answer := (.error .unexpectedEof, []) },
  { count := 1, size := 1, bytes := [1], answer := (.ok [[1]], []) },
  { count := 1, size := 1, bytes := [1, 2], answer := (.ok [[1]], [2]) },
  { count := 2, size := 1, bytes := [], answer := (.error .unexpectedEof, []) },
  { count := 2, size := 1, bytes := [1], answer := (.error .unexpectedEof, []) },
  { count := 2, size := 1, bytes := [1, 2], answer := (.ok [[1], [2]], []) },
  { count := 2, size := 1, bytes := [1, 2, 3], answer := (.ok [[1], [2]], [3]) },
  { count := 3, size := 1, bytes := [], answer := (.error .unexpectedEof, []) },
  { count := 3, size := 1, bytes := [1], answer := (.error .unexpectedEof, []) },
  { count := 3, size := 1, bytes := [1, 2], answer := (.error .unexpectedEof, []) },
  { count := 3, size := 1, bytes := [1, 2, 3], answer := (.ok [[1], [2], [3]], []) },
  { count := 3, size := 1, bytes := [1, 2, 3, 4], answer := (.ok [[1], [2], [3]], [4]) },
  { count := 0, size := 2, bytes := [], answer := (.ok [], []) },
  { count := 0, size := 2, bytes := [1], answer := (.ok [], [1]) },
  { count := 1, size := 2, bytes := [], answer := (.error .unexpectedEof, []) },
  { count := 1, size := 2, bytes := [1], answer := (.error .unexpectedEof, [1]) },
  { count := 1, size := 2, bytes := [1, 2], answer := (.ok [[1, 2]], []) },
  { count := 1, size := 2, bytes := [1, 2, 3], answer := (.ok [[1, 2]], [3]) },
  { count := 2, size := 2, bytes := [], answer := (.error .unexpectedEof, []) },
  { count := 2, size := 2, bytes := [1], answer := (.error .unexpectedEof, [1]) },
  { count := 2, size := 2, bytes := [1, 2], answer := (.error .unexpectedEof, []) },
  { count := 2, size := 2, bytes := [1, 2, 3], answer := (.error .unexpectedEof, [3]) },
  { count := 2, size := 2, bytes := [1, 2, 3, 4], answer := (.ok [[1, 2], [3, 4]], []) },
  { count := 2, size := 2, bytes := [1, 2, 3, 4, 5], answer := (.ok [[1, 2], [3, 4]], [5]) },
  { count := 3, size := 2, bytes := [], answer := (.error .unexpectedEof, []) },
  { count := 3, size := 2, bytes := [1], answer := (.error .unexpectedEof, [1]) },
  { count := 3, size := 2, bytes := [1, 2], answer := (.error .unexpectedEof, []) },
  { count := 3, size := 2, bytes := [1, 2, 3], answer := (.error .unexpectedEof, [3]) },
  { count := 3, size := 2, bytes := [1, 2, 3, 4], answer := (.error .unexpectedEof, []) },
  { count := 3, size := 2, bytes := [1, 2, 3, 4, 5], answer := (.error .unexpectedEof, [5]) },
  { count := 3, size := 2, bytes := [1, 2, 3, 4, 5, 6], answer := (.ok [[1, 2], [3, 4], [5, 6]], []) },
  { count := 3, size := 2, bytes := [1, 2, 3, 4, 5, 6, 7], answer := (.ok [[1, 2], [3, 4], [5, 6]], [7]) },
  { count := 0, size := 3, bytes := [], answer := (.ok [], []) },
  { count := 0, size := 3, bytes := [1], answer := (.ok [], [1]) },
  { count := 1, size := 3, bytes := [], answer := (.error .unexpectedEof, []) },
  { count := 1, size := 3, bytes := [1], answer := (.error .unexpectedEof, [1]) },
  { count := 1, size := 3, bytes := [1, 2], answer := (.error .unexpectedEof, [1, 2]) },
  { count := 1, size := 3, bytes := [1, 2, 3], answer := (.ok [[1, 2, 3]], []) },
  { count := 1, size := 3, bytes := [1, 2, 3, 4], answer := (.ok [[1, 2, 3]], [4]) },
  { count := 2, size := 3, bytes := [], answer := (.error .unexpectedEof, []) },
  { count := 2, size := 3, bytes := [1], answer := (.error .unexpectedEof, [1]) },
  { count := 2, size := 3, bytes := [1, 2], answer := (.error .unexpectedEof, [1, 2]) },
  { count := 2, size := 3, bytes := [1, 2, 3], answer := (.error .unexpectedEof, []) },
  { count := 2, size := 3, bytes := [1, 2, 3, 4], answer := (.error .unexpectedEof, [4]) },
  { count := 2, size := 3, bytes := [1, 2, 3, 4, 5], answer := (.error .unexpectedEof, [4, 5]) },
  { count := 2, size := 3, bytes := [1, 2, 3, 4, 5, 6], answer := (.ok [[1, 2, 3], [4, 5, 6]], []) },
  { count := 2, size := 3, bytes := [1, 2, 3, 4, 5, 6, 7], answer := (.ok [[1, 2, 3], [4, 5, 6]], [7]) },
  { count := 3, size := 3, bytes := [], answer := (.error .unexpectedEof, []) },
  { count := 3, size := 3, bytes := [1], answer := (.error .unexpectedEof, [1]) },
  { count := 3, size := 3, bytes := [1, 2], answer := (.error .unexpectedEof, [1, 2]) },
  { count := 3, size := 3, bytes := [1, 2, 3], answer := (.error .unexpectedEof, []) },
  { count := 3, size := 3, bytes := [1, 2, 3, 4], answer := (.error .unexpectedEof, [4]) },
  { count := 3, size := 3, bytes := [1, 2, 3, 4, 5], answer := (.error .unexpectedEof, [4, 5]) },
  { count := 3, size := 3, bytes := [1, 2, 3, 4, 5, 6], answer := (.error .unexpectedEof, []) },
  { count := 3, size := 3, bytes := [1, 2, 3, 4, 5, 6, 7], answer := (.error .unexpectedEof, [7]) },
  { count := 3, size := 3, bytes := [1, 2, 3, 4, 5, 6, 7, 8], answer := (.error .unexpectedEof, [7, 8]) },
  { count := 3, size := 3, bytes := [1, 2, 3, 4, 5, 6, 7, 8, 9], answer := (.ok [[1, 2, 3], [4, 5, 6], [7, 8, 9]], []) },
  { count := 3, size := 3, bytes := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10], answer := (.ok [[1, 2, 3], [4, 5, 6], [7, 8, 9]], [10]) },
  { count := 0, size := 64, bytes := [], answer := (.ok [], []) },
  { count := 0, size := 64, bytes := [1], answer := (.ok [], [1]) },
  { count := 1, size := 64, bytes := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63], answer := (.error .unexpectedEof, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]) },
  { count := 1, size := 64, bytes := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64], answer := (.ok [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64]], []) },
  { count := 1, size := 64, bytes := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65], answer := (.ok [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64]], [65]) },
  { count := 2, size := 64, bytes := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127], answer := (.error .unexpectedEof, [65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]) },
  { count := 2, size := 64, bytes := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128], answer := (.ok [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64], [65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128]], []) },
  { count := 2, size := 64, bytes := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129], answer := (.ok [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64], [65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128]], [129]) },
  { count := 0, size := 192, bytes := [], answer := (.ok [], []) },
  { count := 0, size := 192, bytes := [1], answer := (.ok [], [1]) },
  { count := 1, size := 192, bytes := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191], answer := (.error .unexpectedEof, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191]) },
  { count := 1, size := 192, bytes := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192], answer := (.ok [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192]], []) },
  { count := 1, size := 192, bytes := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193], answer := (.ok [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192]], [193]) },
  { count := 2, size := 192, bytes := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132], answer := (.error .unexpectedEof, [193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132]) },
  { count := 2, size := 192, bytes := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133], answer := (.ok [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192], [193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133]], []) },
  { count := 2, size := 192, bytes := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134], answer := (.ok [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192], [193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133]], [134]) },
  { count := 9, size := 1, bytes := [1, 2, 3, 4, 5, 6, 7, 8, 9], answer := (.ok [[1], [2], [3], [4], [5], [6], [7], [8], [9]], []) },
  { count := 256, size := 1, bytes := [1], answer := (.error .unexpectedEof, []) },
  { count := 65536, size := 1, bytes := [1], answer := (.error .unexpectedEof, []) },
  { count := 4294967296, size := 1, bytes := [1], answer := (.error .unexpectedEof, []) },
  { count := 9223372036854775808, size := 1, bytes := [1], answer := (.error .unexpectedEof, []) },
  { count := 18446744073709551615, size := 1, bytes := [1], answer := (.error .unexpectedEof, []) },
  { count := 2, size := 1, bytes := [0, 255], answer := (.ok [[0], [255]], []) }
]

/-- On each row, `Model.read` with `Model.readExact .corez` gives what the crate gave, each item as
a list. -/
theorem read_eq : ∀ r ∈ reads,
    asLists (Model.read (Fin.ofNat (2^64) r.count) (Model.readExact .corez r.size)
      r.bytes) = r.answer := by
  decide +kernel

/-- On each row, `Model.readCollected id` with `Model.readExact .corez` gives what the crate gave,
each item as a list. -/
theorem readCollected_eq : ∀ r ∈ reads,
    asLists (Model.readCollected id (Fin.ofNat (2^64) r.count) (Model.readExact .corez r.size)
      r.bytes) = r.answer := by
  decide +kernel

/-- On each row, `Model.readCollectedMut id` with `Model.readExact .corez` gives what the crate
gave, each item as a list. -/
theorem readCollectedMut_eq : ∀ r ∈ reads,
    asLists (Model.readCollectedMut id (Fin.ofNat (2^64) r.count) (Model.readExact .corez r.size)
      r.bytes) = r.answer := by
  decide +kernel

/-- What `Array::read`, `Array::read_collected` and `Array::read_collected_mut` each answer
with `refusing` as the item reader. The three gave the same answer on every row where the
table was generated. -/
def readRefusing : List ReadRefusing := [
  { count := 0, bytes := [], answer := (.ok [], []) },
  { count := 0, bytes := [1], answer := (.ok [], [1]) },
  { count := 0, bytes := [255], answer := (.ok [], [255]) },
  { count := 1, bytes := [], answer := (.error .unexpectedEof, []) },
  { count := 1, bytes := [1], answer := (.ok [1], []) },
  { count := 1, bytes := [255], answer := (.error .invalidInput, []) },
  { count := 1, bytes := [1, 2], answer := (.ok [1], [2]) },
  { count := 1, bytes := [255, 2], answer := (.error .invalidInput, [2]) },
  { count := 1, bytes := [1, 255], answer := (.ok [1], [255]) },
  { count := 2, bytes := [], answer := (.error .unexpectedEof, []) },
  { count := 2, bytes := [1], answer := (.error .unexpectedEof, []) },
  { count := 2, bytes := [255], answer := (.error .invalidInput, []) },
  { count := 2, bytes := [1, 2], answer := (.ok [1, 2], []) },
  { count := 2, bytes := [255, 2], answer := (.error .invalidInput, [2]) },
  { count := 2, bytes := [1, 255], answer := (.error .invalidInput, []) },
  { count := 2, bytes := [1, 2, 3], answer := (.ok [1, 2], [3]) },
  { count := 2, bytes := [255, 2, 3], answer := (.error .invalidInput, [2, 3]) },
  { count := 2, bytes := [1, 255, 3], answer := (.error .invalidInput, [3]) },
  { count := 2, bytes := [1, 2, 255], answer := (.ok [1, 2], [255]) },
  { count := 3, bytes := [], answer := (.error .unexpectedEof, []) },
  { count := 3, bytes := [1], answer := (.error .unexpectedEof, []) },
  { count := 3, bytes := [255], answer := (.error .invalidInput, []) },
  { count := 3, bytes := [1, 2], answer := (.error .unexpectedEof, []) },
  { count := 3, bytes := [255, 2], answer := (.error .invalidInput, [2]) },
  { count := 3, bytes := [1, 255], answer := (.error .invalidInput, []) },
  { count := 3, bytes := [1, 2, 3], answer := (.ok [1, 2, 3], []) },
  { count := 3, bytes := [255, 2, 3], answer := (.error .invalidInput, [2, 3]) },
  { count := 3, bytes := [1, 255, 3], answer := (.error .invalidInput, [3]) },
  { count := 3, bytes := [1, 2, 255], answer := (.error .invalidInput, []) },
  { count := 3, bytes := [1, 2, 3, 4], answer := (.ok [1, 2, 3], [4]) },
  { count := 3, bytes := [255, 2, 3, 4], answer := (.error .invalidInput, [2, 3, 4]) },
  { count := 3, bytes := [1, 255, 3, 4], answer := (.error .invalidInput, [3, 4]) },
  { count := 3, bytes := [1, 2, 255, 4], answer := (.error .invalidInput, [4]) },
  { count := 3, bytes := [1, 2, 3, 255], answer := (.ok [1, 2, 3], [255]) }
]

/-- On each row, `Model.read` with `refusing .corez` gives what the crate gave. -/
theorem readRefusing_eq : ∀ r ∈ readRefusing,
    Model.read (Fin.ofNat (2^64) r.count) (refusing .corez) r.bytes = r.answer := by
  decide +kernel

/-- On each row, `Model.readCollected id` with `refusing .corez` gives what the crate gave. -/
theorem readCollectedRefusing_eq : ∀ r ∈ readRefusing,
    Model.readCollected id (Fin.ofNat (2^64) r.count) (refusing .corez) r.bytes = r.answer := by
  decide +kernel

/-- On each row, `Model.readCollectedMut id` with `refusing .corez` gives what the crate gave. -/
theorem readCollectedMutRefusing_eq : ∀ r ∈ readRefusing,
    Model.readCollectedMut id (Fin.ofNat (2^64) r.count) (refusing .corez) r.bytes = r.answer := by
  decide +kernel

/-- What `Array::write` answers when the writer is a `Vec<u8>`. -/
def write : List Write := [
  { held := [9], items := [], answer := (.ok (), [9]) },
  { held := [9], items := [[]], answer := (.ok (), [9]) },
  { held := [9], items := [[], []], answer := (.ok (), [9]) },
  { held := [9], items := [[], [], []], answer := (.ok (), [9]) },
  { held := [9], items := [[1]], answer := (.ok (), [9, 1]) },
  { held := [9], items := [[1], [2]], answer := (.ok (), [9, 1, 2]) },
  { held := [9], items := [[1], [2], [3]], answer := (.ok (), [9, 1, 2, 3]) },
  { held := [9], items := [[1, 2]], answer := (.ok (), [9, 1, 2]) },
  { held := [9], items := [[1, 2], [3, 4]], answer := (.ok (), [9, 1, 2, 3, 4]) },
  { held := [9], items := [[1, 2], [3, 4], [5, 6]], answer := (.ok (), [9, 1, 2, 3, 4, 5, 6]) },
  { held := [9], items := [[1, 2, 3]], answer := (.ok (), [9, 1, 2, 3]) },
  { held := [9], items := [[1, 2, 3], [4, 5, 6]], answer := (.ok (), [9, 1, 2, 3, 4, 5, 6]) },
  { held := [9], items := [[1, 2, 3], [4, 5, 6], [7, 8, 9]], answer := (.ok (), [9, 1, 2, 3, 4, 5, 6, 7, 8, 9]) },
  { held := [9], items := [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64], [65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128]], answer := (.ok (), [9, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128]) },
  { held := [], items := [[]], answer := (.ok (), []) },
  { held := [], items := [[1, 2], [3, 4]], answer := (.ok (), [1, 2, 3, 4]) },
  { held := [9], items := [[0, 255]], answer := (.ok (), [9, 0, 255]) }
]

/-- On each row, `Model.write` with `Model.writeAll` gives what the crate gave. -/
theorem write_eq : ∀ r ∈ write,
    Model.write r.items Model.writeAll r.held = r.answer := by
  decide +kernel

/-- What `Array::write` answers with `refusing_write` as the item writer, when the writer is
a `Vec<u8>` holding `[9]`. -/
def writeRefusing : List WriteRefusing := [
  { items := [[255]], answer := (.error .invalidInput, [9, 255]) },
  { items := [[255], [2]], answer := (.error .invalidInput, [9, 255]) },
  { items := [[1], [255]], answer := (.error .invalidInput, [9, 1, 255]) },
  { items := [[255], [2], [3]], answer := (.error .invalidInput, [9, 255]) },
  { items := [[1], [255], [3]], answer := (.error .invalidInput, [9, 1, 255]) },
  { items := [[1], [2], [255]], answer := (.error .invalidInput, [9, 1, 2, 255]) },
  { items := [[255], [254]], answer := (.error .invalidInput, [9, 255]) },
  { items := [[254], [255]], answer := (.error .writeZero, [9, 254]) },
  { items := [[255], [254], [3]], answer := (.error .invalidInput, [9, 255]) },
  { items := [[254], [255], [3]], answer := (.error .writeZero, [9, 254]) },
  { items := [[255], [2], [254]], answer := (.error .invalidInput, [9, 255]) },
  { items := [[254], [2], [255]], answer := (.error .writeZero, [9, 254]) },
  { items := [[1], [255], [254]], answer := (.error .invalidInput, [9, 1, 255]) },
  { items := [[1], [254], [255]], answer := (.error .writeZero, [9, 1, 254]) }
]

/-- On each row, `Model.write` with `refusingWrite` gives what the crate gave. -/
theorem writeRefusing_eq : ∀ r ∈ writeRefusing,
    Model.write r.items refusingWrite [9] = r.answer := by
  decide +kernel

/-- What `Array::write` answers when the writer is a fixed block `&mut [u8]`. -/
def writeFixed : List WriteFixed := [
  { items := [], room := 0, answer := (.ok (), ([], 0)) },
  { items := [], room := 1, answer := (.ok (), ([], 1)) },
  { items := [[]], room := 0, answer := (.ok (), ([], 0)) },
  { items := [[]], room := 1, answer := (.ok (), ([], 1)) },
  { items := [[], []], room := 0, answer := (.ok (), ([], 0)) },
  { items := [[], []], room := 1, answer := (.ok (), ([], 1)) },
  { items := [[], [], []], room := 0, answer := (.ok (), ([], 0)) },
  { items := [[], [], []], room := 1, answer := (.ok (), ([], 1)) },
  { items := [[1]], room := 0, answer := (.error .writeZero, ([], 0)) },
  { items := [[1]], room := 1, answer := (.ok (), ([1], 0)) },
  { items := [[1]], room := 2, answer := (.ok (), ([1], 1)) },
  { items := [[1], [2]], room := 0, answer := (.error .writeZero, ([], 0)) },
  { items := [[1], [2]], room := 1, answer := (.error .writeZero, ([1], 0)) },
  { items := [[1], [2]], room := 2, answer := (.ok (), ([1, 2], 0)) },
  { items := [[1], [2]], room := 3, answer := (.ok (), ([1, 2], 1)) },
  { items := [[1], [2], [3]], room := 0, answer := (.error .writeZero, ([], 0)) },
  { items := [[1], [2], [3]], room := 1, answer := (.error .writeZero, ([1], 0)) },
  { items := [[1], [2], [3]], room := 2, answer := (.error .writeZero, ([1, 2], 0)) },
  { items := [[1], [2], [3]], room := 3, answer := (.ok (), ([1, 2, 3], 0)) },
  { items := [[1], [2], [3]], room := 4, answer := (.ok (), ([1, 2, 3], 1)) },
  { items := [[1, 2]], room := 0, answer := (.error .writeZero, ([], 0)) },
  { items := [[1, 2]], room := 1, answer := (.error .writeZero, ([], 1)) },
  { items := [[1, 2]], room := 2, answer := (.ok (), ([1, 2], 0)) },
  { items := [[1, 2]], room := 3, answer := (.ok (), ([1, 2], 1)) },
  { items := [[1, 2], [3, 4]], room := 0, answer := (.error .writeZero, ([], 0)) },
  { items := [[1, 2], [3, 4]], room := 1, answer := (.error .writeZero, ([], 1)) },
  { items := [[1, 2], [3, 4]], room := 2, answer := (.error .writeZero, ([1, 2], 0)) },
  { items := [[1, 2], [3, 4]], room := 3, answer := (.error .writeZero, ([1, 2], 1)) },
  { items := [[1, 2], [3, 4]], room := 4, answer := (.ok (), ([1, 2, 3, 4], 0)) },
  { items := [[1, 2], [3, 4]], room := 5, answer := (.ok (), ([1, 2, 3, 4], 1)) },
  { items := [[1, 2], [3, 4], [5, 6]], room := 0, answer := (.error .writeZero, ([], 0)) },
  { items := [[1, 2], [3, 4], [5, 6]], room := 1, answer := (.error .writeZero, ([], 1)) },
  { items := [[1, 2], [3, 4], [5, 6]], room := 2, answer := (.error .writeZero, ([1, 2], 0)) },
  { items := [[1, 2], [3, 4], [5, 6]], room := 3, answer := (.error .writeZero, ([1, 2], 1)) },
  { items := [[1, 2], [3, 4], [5, 6]], room := 4, answer := (.error .writeZero, ([1, 2, 3, 4], 0)) },
  { items := [[1, 2], [3, 4], [5, 6]], room := 5, answer := (.error .writeZero, ([1, 2, 3, 4], 1)) },
  { items := [[1, 2], [3, 4], [5, 6]], room := 6, answer := (.ok (), ([1, 2, 3, 4, 5, 6], 0)) },
  { items := [[1, 2], [3, 4], [5, 6]], room := 7, answer := (.ok (), ([1, 2, 3, 4, 5, 6], 1)) },
  { items := [[1, 2, 3]], room := 0, answer := (.error .writeZero, ([], 0)) },
  { items := [[1, 2, 3]], room := 1, answer := (.error .writeZero, ([], 1)) },
  { items := [[1, 2, 3]], room := 2, answer := (.error .writeZero, ([], 2)) },
  { items := [[1, 2, 3]], room := 3, answer := (.ok (), ([1, 2, 3], 0)) },
  { items := [[1, 2, 3]], room := 4, answer := (.ok (), ([1, 2, 3], 1)) },
  { items := [[1, 2, 3], [4, 5, 6]], room := 0, answer := (.error .writeZero, ([], 0)) },
  { items := [[1, 2, 3], [4, 5, 6]], room := 1, answer := (.error .writeZero, ([], 1)) },
  { items := [[1, 2, 3], [4, 5, 6]], room := 2, answer := (.error .writeZero, ([], 2)) },
  { items := [[1, 2, 3], [4, 5, 6]], room := 3, answer := (.error .writeZero, ([1, 2, 3], 0)) },
  { items := [[1, 2, 3], [4, 5, 6]], room := 4, answer := (.error .writeZero, ([1, 2, 3], 1)) },
  { items := [[1, 2, 3], [4, 5, 6]], room := 5, answer := (.error .writeZero, ([1, 2, 3], 2)) },
  { items := [[1, 2, 3], [4, 5, 6]], room := 6, answer := (.ok (), ([1, 2, 3, 4, 5, 6], 0)) },
  { items := [[1, 2, 3], [4, 5, 6]], room := 7, answer := (.ok (), ([1, 2, 3, 4, 5, 6], 1)) },
  { items := [[1, 2, 3], [4, 5, 6], [7, 8, 9]], room := 0, answer := (.error .writeZero, ([], 0)) },
  { items := [[1, 2, 3], [4, 5, 6], [7, 8, 9]], room := 1, answer := (.error .writeZero, ([], 1)) },
  { items := [[1, 2, 3], [4, 5, 6], [7, 8, 9]], room := 2, answer := (.error .writeZero, ([], 2)) },
  { items := [[1, 2, 3], [4, 5, 6], [7, 8, 9]], room := 3, answer := (.error .writeZero, ([1, 2, 3], 0)) },
  { items := [[1, 2, 3], [4, 5, 6], [7, 8, 9]], room := 4, answer := (.error .writeZero, ([1, 2, 3], 1)) },
  { items := [[1, 2, 3], [4, 5, 6], [7, 8, 9]], room := 5, answer := (.error .writeZero, ([1, 2, 3], 2)) },
  { items := [[1, 2, 3], [4, 5, 6], [7, 8, 9]], room := 6, answer := (.error .writeZero, ([1, 2, 3, 4, 5, 6], 0)) },
  { items := [[1, 2, 3], [4, 5, 6], [7, 8, 9]], room := 7, answer := (.error .writeZero, ([1, 2, 3, 4, 5, 6], 1)) },
  { items := [[1, 2, 3], [4, 5, 6], [7, 8, 9]], room := 8, answer := (.error .writeZero, ([1, 2, 3, 4, 5, 6], 2)) },
  { items := [[1, 2, 3], [4, 5, 6], [7, 8, 9]], room := 9, answer := (.ok (), ([1, 2, 3, 4, 5, 6, 7, 8, 9], 0)) },
  { items := [[1, 2, 3], [4, 5, 6], [7, 8, 9]], room := 10, answer := (.ok (), ([1, 2, 3, 4, 5, 6, 7, 8, 9], 1)) },
  { items := [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64], [65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128]], room := 63, answer := (.error .writeZero, ([], 63)) },
  { items := [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64], [65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128]], room := 127, answer := (.error .writeZero, ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64], 63)) },
  { items := [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64], [65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128]], room := 128, answer := (.ok (), ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128], 0)) },
  { items := [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64], [65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128]], room := 129, answer := (.ok (), ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128], 1)) }
]

/-- On each row, `Model.write` with `writeAllFixed .corez` gives what the crate gave. -/
theorem writeFixed_eq : ∀ r ∈ writeFixed,
    Model.write r.items (writeAllFixed .corez) ([], r.room) = r.answer := by
  decide +kernel

end Corez

/-! ## The crate built with `std`, which reads and writes through the standard library -/

namespace Std

/-- What `Array::read`, `Array::read_collected` and `Array::read_collected_mut` each answer
with `read_exact` as the item reader. The three gave the same answer on every row where the
table was generated. -/
def reads : List Read := [
  { count := 0, size := 0, bytes := [], answer := (.ok [], []) },
  { count := 0, size := 0, bytes := [1], answer := (.ok [], [1]) },
  { count := 1, size := 0, bytes := [], answer := (.ok [[]], []) },
  { count := 1, size := 0, bytes := [1], answer := (.ok [[]], [1]) },
  { count := 2, size := 0, bytes := [], answer := (.ok [[], []], []) },
  { count := 2, size := 0, bytes := [1], answer := (.ok [[], []], [1]) },
  { count := 3, size := 0, bytes := [], answer := (.ok [[], [], []], []) },
  { count := 3, size := 0, bytes := [1], answer := (.ok [[], [], []], [1]) },
  { count := 0, size := 1, bytes := [], answer := (.ok [], []) },
  { count := 0, size := 1, bytes := [1], answer := (.ok [], [1]) },
  { count := 1, size := 1, bytes := [], answer := (.error .unexpectedEof, []) },
  { count := 1, size := 1, bytes := [1], answer := (.ok [[1]], []) },
  { count := 1, size := 1, bytes := [1, 2], answer := (.ok [[1]], [2]) },
  { count := 2, size := 1, bytes := [], answer := (.error .unexpectedEof, []) },
  { count := 2, size := 1, bytes := [1], answer := (.error .unexpectedEof, []) },
  { count := 2, size := 1, bytes := [1, 2], answer := (.ok [[1], [2]], []) },
  { count := 2, size := 1, bytes := [1, 2, 3], answer := (.ok [[1], [2]], [3]) },
  { count := 3, size := 1, bytes := [], answer := (.error .unexpectedEof, []) },
  { count := 3, size := 1, bytes := [1], answer := (.error .unexpectedEof, []) },
  { count := 3, size := 1, bytes := [1, 2], answer := (.error .unexpectedEof, []) },
  { count := 3, size := 1, bytes := [1, 2, 3], answer := (.ok [[1], [2], [3]], []) },
  { count := 3, size := 1, bytes := [1, 2, 3, 4], answer := (.ok [[1], [2], [3]], [4]) },
  { count := 0, size := 2, bytes := [], answer := (.ok [], []) },
  { count := 0, size := 2, bytes := [1], answer := (.ok [], [1]) },
  { count := 1, size := 2, bytes := [], answer := (.error .unexpectedEof, []) },
  { count := 1, size := 2, bytes := [1], answer := (.error .unexpectedEof, []) },
  { count := 1, size := 2, bytes := [1, 2], answer := (.ok [[1, 2]], []) },
  { count := 1, size := 2, bytes := [1, 2, 3], answer := (.ok [[1, 2]], [3]) },
  { count := 2, size := 2, bytes := [], answer := (.error .unexpectedEof, []) },
  { count := 2, size := 2, bytes := [1], answer := (.error .unexpectedEof, []) },
  { count := 2, size := 2, bytes := [1, 2], answer := (.error .unexpectedEof, []) },
  { count := 2, size := 2, bytes := [1, 2, 3], answer := (.error .unexpectedEof, []) },
  { count := 2, size := 2, bytes := [1, 2, 3, 4], answer := (.ok [[1, 2], [3, 4]], []) },
  { count := 2, size := 2, bytes := [1, 2, 3, 4, 5], answer := (.ok [[1, 2], [3, 4]], [5]) },
  { count := 3, size := 2, bytes := [], answer := (.error .unexpectedEof, []) },
  { count := 3, size := 2, bytes := [1], answer := (.error .unexpectedEof, []) },
  { count := 3, size := 2, bytes := [1, 2], answer := (.error .unexpectedEof, []) },
  { count := 3, size := 2, bytes := [1, 2, 3], answer := (.error .unexpectedEof, []) },
  { count := 3, size := 2, bytes := [1, 2, 3, 4], answer := (.error .unexpectedEof, []) },
  { count := 3, size := 2, bytes := [1, 2, 3, 4, 5], answer := (.error .unexpectedEof, []) },
  { count := 3, size := 2, bytes := [1, 2, 3, 4, 5, 6], answer := (.ok [[1, 2], [3, 4], [5, 6]], []) },
  { count := 3, size := 2, bytes := [1, 2, 3, 4, 5, 6, 7], answer := (.ok [[1, 2], [3, 4], [5, 6]], [7]) },
  { count := 0, size := 3, bytes := [], answer := (.ok [], []) },
  { count := 0, size := 3, bytes := [1], answer := (.ok [], [1]) },
  { count := 1, size := 3, bytes := [], answer := (.error .unexpectedEof, []) },
  { count := 1, size := 3, bytes := [1], answer := (.error .unexpectedEof, []) },
  { count := 1, size := 3, bytes := [1, 2], answer := (.error .unexpectedEof, []) },
  { count := 1, size := 3, bytes := [1, 2, 3], answer := (.ok [[1, 2, 3]], []) },
  { count := 1, size := 3, bytes := [1, 2, 3, 4], answer := (.ok [[1, 2, 3]], [4]) },
  { count := 2, size := 3, bytes := [], answer := (.error .unexpectedEof, []) },
  { count := 2, size := 3, bytes := [1], answer := (.error .unexpectedEof, []) },
  { count := 2, size := 3, bytes := [1, 2], answer := (.error .unexpectedEof, []) },
  { count := 2, size := 3, bytes := [1, 2, 3], answer := (.error .unexpectedEof, []) },
  { count := 2, size := 3, bytes := [1, 2, 3, 4], answer := (.error .unexpectedEof, []) },
  { count := 2, size := 3, bytes := [1, 2, 3, 4, 5], answer := (.error .unexpectedEof, []) },
  { count := 2, size := 3, bytes := [1, 2, 3, 4, 5, 6], answer := (.ok [[1, 2, 3], [4, 5, 6]], []) },
  { count := 2, size := 3, bytes := [1, 2, 3, 4, 5, 6, 7], answer := (.ok [[1, 2, 3], [4, 5, 6]], [7]) },
  { count := 3, size := 3, bytes := [], answer := (.error .unexpectedEof, []) },
  { count := 3, size := 3, bytes := [1], answer := (.error .unexpectedEof, []) },
  { count := 3, size := 3, bytes := [1, 2], answer := (.error .unexpectedEof, []) },
  { count := 3, size := 3, bytes := [1, 2, 3], answer := (.error .unexpectedEof, []) },
  { count := 3, size := 3, bytes := [1, 2, 3, 4], answer := (.error .unexpectedEof, []) },
  { count := 3, size := 3, bytes := [1, 2, 3, 4, 5], answer := (.error .unexpectedEof, []) },
  { count := 3, size := 3, bytes := [1, 2, 3, 4, 5, 6], answer := (.error .unexpectedEof, []) },
  { count := 3, size := 3, bytes := [1, 2, 3, 4, 5, 6, 7], answer := (.error .unexpectedEof, []) },
  { count := 3, size := 3, bytes := [1, 2, 3, 4, 5, 6, 7, 8], answer := (.error .unexpectedEof, []) },
  { count := 3, size := 3, bytes := [1, 2, 3, 4, 5, 6, 7, 8, 9], answer := (.ok [[1, 2, 3], [4, 5, 6], [7, 8, 9]], []) },
  { count := 3, size := 3, bytes := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10], answer := (.ok [[1, 2, 3], [4, 5, 6], [7, 8, 9]], [10]) },
  { count := 0, size := 64, bytes := [], answer := (.ok [], []) },
  { count := 0, size := 64, bytes := [1], answer := (.ok [], [1]) },
  { count := 1, size := 64, bytes := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63], answer := (.error .unexpectedEof, []) },
  { count := 1, size := 64, bytes := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64], answer := (.ok [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64]], []) },
  { count := 1, size := 64, bytes := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65], answer := (.ok [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64]], [65]) },
  { count := 2, size := 64, bytes := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127], answer := (.error .unexpectedEof, []) },
  { count := 2, size := 64, bytes := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128], answer := (.ok [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64], [65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128]], []) },
  { count := 2, size := 64, bytes := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129], answer := (.ok [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64], [65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128]], [129]) },
  { count := 0, size := 192, bytes := [], answer := (.ok [], []) },
  { count := 0, size := 192, bytes := [1], answer := (.ok [], [1]) },
  { count := 1, size := 192, bytes := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191], answer := (.error .unexpectedEof, []) },
  { count := 1, size := 192, bytes := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192], answer := (.ok [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192]], []) },
  { count := 1, size := 192, bytes := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193], answer := (.ok [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192]], [193]) },
  { count := 2, size := 192, bytes := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132], answer := (.error .unexpectedEof, []) },
  { count := 2, size := 192, bytes := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133], answer := (.ok [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192], [193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133]], []) },
  { count := 2, size := 192, bytes := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134], answer := (.ok [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192], [193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133]], [134]) },
  { count := 9, size := 1, bytes := [1, 2, 3, 4, 5, 6, 7, 8, 9], answer := (.ok [[1], [2], [3], [4], [5], [6], [7], [8], [9]], []) },
  { count := 256, size := 1, bytes := [1], answer := (.error .unexpectedEof, []) },
  { count := 65536, size := 1, bytes := [1], answer := (.error .unexpectedEof, []) },
  { count := 4294967296, size := 1, bytes := [1], answer := (.error .unexpectedEof, []) },
  { count := 9223372036854775808, size := 1, bytes := [1], answer := (.error .unexpectedEof, []) },
  { count := 18446744073709551615, size := 1, bytes := [1], answer := (.error .unexpectedEof, []) },
  { count := 2, size := 1, bytes := [0, 255], answer := (.ok [[0], [255]], []) }
]

/-- On each row, `Model.read` with `Model.readExact .std` gives what the crate gave, each item as a
list. -/
theorem read_eq : ∀ r ∈ reads,
    asLists (Model.read (Fin.ofNat (2^64) r.count) (Model.readExact .std r.size)
      r.bytes) = r.answer := by
  decide +kernel

/-- On each row, `Model.readCollected id` with `Model.readExact .std` gives what the crate gave,
each item as a list. -/
theorem readCollected_eq : ∀ r ∈ reads,
    asLists (Model.readCollected id (Fin.ofNat (2^64) r.count) (Model.readExact .std r.size)
      r.bytes) = r.answer := by
  decide +kernel

/-- On each row, `Model.readCollectedMut id` with `Model.readExact .std` gives what the crate gave,
each item as a list. -/
theorem readCollectedMut_eq : ∀ r ∈ reads,
    asLists (Model.readCollectedMut id (Fin.ofNat (2^64) r.count) (Model.readExact .std r.size)
      r.bytes) = r.answer := by
  decide +kernel

/-- What `Array::read`, `Array::read_collected` and `Array::read_collected_mut` each answer
with `refusing` as the item reader. The three gave the same answer on every row where the
table was generated. -/
def readRefusing : List ReadRefusing := [
  { count := 0, bytes := [], answer := (.ok [], []) },
  { count := 0, bytes := [1], answer := (.ok [], [1]) },
  { count := 0, bytes := [255], answer := (.ok [], [255]) },
  { count := 1, bytes := [], answer := (.error .unexpectedEof, []) },
  { count := 1, bytes := [1], answer := (.ok [1], []) },
  { count := 1, bytes := [255], answer := (.error .invalidInput, []) },
  { count := 1, bytes := [1, 2], answer := (.ok [1], [2]) },
  { count := 1, bytes := [255, 2], answer := (.error .invalidInput, [2]) },
  { count := 1, bytes := [1, 255], answer := (.ok [1], [255]) },
  { count := 2, bytes := [], answer := (.error .unexpectedEof, []) },
  { count := 2, bytes := [1], answer := (.error .unexpectedEof, []) },
  { count := 2, bytes := [255], answer := (.error .invalidInput, []) },
  { count := 2, bytes := [1, 2], answer := (.ok [1, 2], []) },
  { count := 2, bytes := [255, 2], answer := (.error .invalidInput, [2]) },
  { count := 2, bytes := [1, 255], answer := (.error .invalidInput, []) },
  { count := 2, bytes := [1, 2, 3], answer := (.ok [1, 2], [3]) },
  { count := 2, bytes := [255, 2, 3], answer := (.error .invalidInput, [2, 3]) },
  { count := 2, bytes := [1, 255, 3], answer := (.error .invalidInput, [3]) },
  { count := 2, bytes := [1, 2, 255], answer := (.ok [1, 2], [255]) },
  { count := 3, bytes := [], answer := (.error .unexpectedEof, []) },
  { count := 3, bytes := [1], answer := (.error .unexpectedEof, []) },
  { count := 3, bytes := [255], answer := (.error .invalidInput, []) },
  { count := 3, bytes := [1, 2], answer := (.error .unexpectedEof, []) },
  { count := 3, bytes := [255, 2], answer := (.error .invalidInput, [2]) },
  { count := 3, bytes := [1, 255], answer := (.error .invalidInput, []) },
  { count := 3, bytes := [1, 2, 3], answer := (.ok [1, 2, 3], []) },
  { count := 3, bytes := [255, 2, 3], answer := (.error .invalidInput, [2, 3]) },
  { count := 3, bytes := [1, 255, 3], answer := (.error .invalidInput, [3]) },
  { count := 3, bytes := [1, 2, 255], answer := (.error .invalidInput, []) },
  { count := 3, bytes := [1, 2, 3, 4], answer := (.ok [1, 2, 3], [4]) },
  { count := 3, bytes := [255, 2, 3, 4], answer := (.error .invalidInput, [2, 3, 4]) },
  { count := 3, bytes := [1, 255, 3, 4], answer := (.error .invalidInput, [3, 4]) },
  { count := 3, bytes := [1, 2, 255, 4], answer := (.error .invalidInput, [4]) },
  { count := 3, bytes := [1, 2, 3, 255], answer := (.ok [1, 2, 3], [255]) }
]

/-- On each row, `Model.read` with `refusing .std` gives what the crate gave. -/
theorem readRefusing_eq : ∀ r ∈ readRefusing,
    Model.read (Fin.ofNat (2^64) r.count) (refusing .std) r.bytes = r.answer := by
  decide +kernel

/-- On each row, `Model.readCollected id` with `refusing .std` gives what the crate gave. -/
theorem readCollectedRefusing_eq : ∀ r ∈ readRefusing,
    Model.readCollected id (Fin.ofNat (2^64) r.count) (refusing .std) r.bytes = r.answer := by
  decide +kernel

/-- On each row, `Model.readCollectedMut id` with `refusing .std` gives what the crate gave. -/
theorem readCollectedMutRefusing_eq : ∀ r ∈ readRefusing,
    Model.readCollectedMut id (Fin.ofNat (2^64) r.count) (refusing .std) r.bytes = r.answer := by
  decide +kernel

/-- What `Array::write` answers when the writer is a `Vec<u8>`. -/
def write : List Write := [
  { held := [9], items := [], answer := (.ok (), [9]) },
  { held := [9], items := [[]], answer := (.ok (), [9]) },
  { held := [9], items := [[], []], answer := (.ok (), [9]) },
  { held := [9], items := [[], [], []], answer := (.ok (), [9]) },
  { held := [9], items := [[1]], answer := (.ok (), [9, 1]) },
  { held := [9], items := [[1], [2]], answer := (.ok (), [9, 1, 2]) },
  { held := [9], items := [[1], [2], [3]], answer := (.ok (), [9, 1, 2, 3]) },
  { held := [9], items := [[1, 2]], answer := (.ok (), [9, 1, 2]) },
  { held := [9], items := [[1, 2], [3, 4]], answer := (.ok (), [9, 1, 2, 3, 4]) },
  { held := [9], items := [[1, 2], [3, 4], [5, 6]], answer := (.ok (), [9, 1, 2, 3, 4, 5, 6]) },
  { held := [9], items := [[1, 2, 3]], answer := (.ok (), [9, 1, 2, 3]) },
  { held := [9], items := [[1, 2, 3], [4, 5, 6]], answer := (.ok (), [9, 1, 2, 3, 4, 5, 6]) },
  { held := [9], items := [[1, 2, 3], [4, 5, 6], [7, 8, 9]], answer := (.ok (), [9, 1, 2, 3, 4, 5, 6, 7, 8, 9]) },
  { held := [9], items := [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64], [65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128]], answer := (.ok (), [9, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128]) },
  { held := [], items := [[]], answer := (.ok (), []) },
  { held := [], items := [[1, 2], [3, 4]], answer := (.ok (), [1, 2, 3, 4]) },
  { held := [9], items := [[0, 255]], answer := (.ok (), [9, 0, 255]) }
]

/-- On each row, `Model.write` with `Model.writeAll` gives what the crate gave. -/
theorem write_eq : ∀ r ∈ write,
    Model.write r.items Model.writeAll r.held = r.answer := by
  decide +kernel

/-- What `Array::write` answers with `refusing_write` as the item writer, when the writer is
a `Vec<u8>` holding `[9]`. -/
def writeRefusing : List WriteRefusing := [
  { items := [[255]], answer := (.error .invalidInput, [9, 255]) },
  { items := [[255], [2]], answer := (.error .invalidInput, [9, 255]) },
  { items := [[1], [255]], answer := (.error .invalidInput, [9, 1, 255]) },
  { items := [[255], [2], [3]], answer := (.error .invalidInput, [9, 255]) },
  { items := [[1], [255], [3]], answer := (.error .invalidInput, [9, 1, 255]) },
  { items := [[1], [2], [255]], answer := (.error .invalidInput, [9, 1, 2, 255]) },
  { items := [[255], [254]], answer := (.error .invalidInput, [9, 255]) },
  { items := [[254], [255]], answer := (.error .writeZero, [9, 254]) },
  { items := [[255], [254], [3]], answer := (.error .invalidInput, [9, 255]) },
  { items := [[254], [255], [3]], answer := (.error .writeZero, [9, 254]) },
  { items := [[255], [2], [254]], answer := (.error .invalidInput, [9, 255]) },
  { items := [[254], [2], [255]], answer := (.error .writeZero, [9, 254]) },
  { items := [[1], [255], [254]], answer := (.error .invalidInput, [9, 1, 255]) },
  { items := [[1], [254], [255]], answer := (.error .writeZero, [9, 1, 254]) }
]

/-- On each row, `Model.write` with `refusingWrite` gives what the crate gave. -/
theorem writeRefusing_eq : ∀ r ∈ writeRefusing,
    Model.write r.items refusingWrite [9] = r.answer := by
  decide +kernel

/-- What `Array::write` answers when the writer is a fixed block `&mut [u8]`. -/
def writeFixed : List WriteFixed := [
  { items := [], room := 0, answer := (.ok (), ([], 0)) },
  { items := [], room := 1, answer := (.ok (), ([], 1)) },
  { items := [[]], room := 0, answer := (.ok (), ([], 0)) },
  { items := [[]], room := 1, answer := (.ok (), ([], 1)) },
  { items := [[], []], room := 0, answer := (.ok (), ([], 0)) },
  { items := [[], []], room := 1, answer := (.ok (), ([], 1)) },
  { items := [[], [], []], room := 0, answer := (.ok (), ([], 0)) },
  { items := [[], [], []], room := 1, answer := (.ok (), ([], 1)) },
  { items := [[1]], room := 0, answer := (.error .writeZero, ([], 0)) },
  { items := [[1]], room := 1, answer := (.ok (), ([1], 0)) },
  { items := [[1]], room := 2, answer := (.ok (), ([1], 1)) },
  { items := [[1], [2]], room := 0, answer := (.error .writeZero, ([], 0)) },
  { items := [[1], [2]], room := 1, answer := (.error .writeZero, ([1], 0)) },
  { items := [[1], [2]], room := 2, answer := (.ok (), ([1, 2], 0)) },
  { items := [[1], [2]], room := 3, answer := (.ok (), ([1, 2], 1)) },
  { items := [[1], [2], [3]], room := 0, answer := (.error .writeZero, ([], 0)) },
  { items := [[1], [2], [3]], room := 1, answer := (.error .writeZero, ([1], 0)) },
  { items := [[1], [2], [3]], room := 2, answer := (.error .writeZero, ([1, 2], 0)) },
  { items := [[1], [2], [3]], room := 3, answer := (.ok (), ([1, 2, 3], 0)) },
  { items := [[1], [2], [3]], room := 4, answer := (.ok (), ([1, 2, 3], 1)) },
  { items := [[1, 2]], room := 0, answer := (.error .writeZero, ([], 0)) },
  { items := [[1, 2]], room := 1, answer := (.error .writeZero, ([1], 0)) },
  { items := [[1, 2]], room := 2, answer := (.ok (), ([1, 2], 0)) },
  { items := [[1, 2]], room := 3, answer := (.ok (), ([1, 2], 1)) },
  { items := [[1, 2], [3, 4]], room := 0, answer := (.error .writeZero, ([], 0)) },
  { items := [[1, 2], [3, 4]], room := 1, answer := (.error .writeZero, ([1], 0)) },
  { items := [[1, 2], [3, 4]], room := 2, answer := (.error .writeZero, ([1, 2], 0)) },
  { items := [[1, 2], [3, 4]], room := 3, answer := (.error .writeZero, ([1, 2, 3], 0)) },
  { items := [[1, 2], [3, 4]], room := 4, answer := (.ok (), ([1, 2, 3, 4], 0)) },
  { items := [[1, 2], [3, 4]], room := 5, answer := (.ok (), ([1, 2, 3, 4], 1)) },
  { items := [[1, 2], [3, 4], [5, 6]], room := 0, answer := (.error .writeZero, ([], 0)) },
  { items := [[1, 2], [3, 4], [5, 6]], room := 1, answer := (.error .writeZero, ([1], 0)) },
  { items := [[1, 2], [3, 4], [5, 6]], room := 2, answer := (.error .writeZero, ([1, 2], 0)) },
  { items := [[1, 2], [3, 4], [5, 6]], room := 3, answer := (.error .writeZero, ([1, 2, 3], 0)) },
  { items := [[1, 2], [3, 4], [5, 6]], room := 4, answer := (.error .writeZero, ([1, 2, 3, 4], 0)) },
  { items := [[1, 2], [3, 4], [5, 6]], room := 5, answer := (.error .writeZero, ([1, 2, 3, 4, 5], 0)) },
  { items := [[1, 2], [3, 4], [5, 6]], room := 6, answer := (.ok (), ([1, 2, 3, 4, 5, 6], 0)) },
  { items := [[1, 2], [3, 4], [5, 6]], room := 7, answer := (.ok (), ([1, 2, 3, 4, 5, 6], 1)) },
  { items := [[1, 2, 3]], room := 0, answer := (.error .writeZero, ([], 0)) },
  { items := [[1, 2, 3]], room := 1, answer := (.error .writeZero, ([1], 0)) },
  { items := [[1, 2, 3]], room := 2, answer := (.error .writeZero, ([1, 2], 0)) },
  { items := [[1, 2, 3]], room := 3, answer := (.ok (), ([1, 2, 3], 0)) },
  { items := [[1, 2, 3]], room := 4, answer := (.ok (), ([1, 2, 3], 1)) },
  { items := [[1, 2, 3], [4, 5, 6]], room := 0, answer := (.error .writeZero, ([], 0)) },
  { items := [[1, 2, 3], [4, 5, 6]], room := 1, answer := (.error .writeZero, ([1], 0)) },
  { items := [[1, 2, 3], [4, 5, 6]], room := 2, answer := (.error .writeZero, ([1, 2], 0)) },
  { items := [[1, 2, 3], [4, 5, 6]], room := 3, answer := (.error .writeZero, ([1, 2, 3], 0)) },
  { items := [[1, 2, 3], [4, 5, 6]], room := 4, answer := (.error .writeZero, ([1, 2, 3, 4], 0)) },
  { items := [[1, 2, 3], [4, 5, 6]], room := 5, answer := (.error .writeZero, ([1, 2, 3, 4, 5], 0)) },
  { items := [[1, 2, 3], [4, 5, 6]], room := 6, answer := (.ok (), ([1, 2, 3, 4, 5, 6], 0)) },
  { items := [[1, 2, 3], [4, 5, 6]], room := 7, answer := (.ok (), ([1, 2, 3, 4, 5, 6], 1)) },
  { items := [[1, 2, 3], [4, 5, 6], [7, 8, 9]], room := 0, answer := (.error .writeZero, ([], 0)) },
  { items := [[1, 2, 3], [4, 5, 6], [7, 8, 9]], room := 1, answer := (.error .writeZero, ([1], 0)) },
  { items := [[1, 2, 3], [4, 5, 6], [7, 8, 9]], room := 2, answer := (.error .writeZero, ([1, 2], 0)) },
  { items := [[1, 2, 3], [4, 5, 6], [7, 8, 9]], room := 3, answer := (.error .writeZero, ([1, 2, 3], 0)) },
  { items := [[1, 2, 3], [4, 5, 6], [7, 8, 9]], room := 4, answer := (.error .writeZero, ([1, 2, 3, 4], 0)) },
  { items := [[1, 2, 3], [4, 5, 6], [7, 8, 9]], room := 5, answer := (.error .writeZero, ([1, 2, 3, 4, 5], 0)) },
  { items := [[1, 2, 3], [4, 5, 6], [7, 8, 9]], room := 6, answer := (.error .writeZero, ([1, 2, 3, 4, 5, 6], 0)) },
  { items := [[1, 2, 3], [4, 5, 6], [7, 8, 9]], room := 7, answer := (.error .writeZero, ([1, 2, 3, 4, 5, 6, 7], 0)) },
  { items := [[1, 2, 3], [4, 5, 6], [7, 8, 9]], room := 8, answer := (.error .writeZero, ([1, 2, 3, 4, 5, 6, 7, 8], 0)) },
  { items := [[1, 2, 3], [4, 5, 6], [7, 8, 9]], room := 9, answer := (.ok (), ([1, 2, 3, 4, 5, 6, 7, 8, 9], 0)) },
  { items := [[1, 2, 3], [4, 5, 6], [7, 8, 9]], room := 10, answer := (.ok (), ([1, 2, 3, 4, 5, 6, 7, 8, 9], 1)) },
  { items := [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64], [65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128]], room := 63, answer := (.error .writeZero, ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63], 0)) },
  { items := [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64], [65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128]], room := 127, answer := (.error .writeZero, ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127], 0)) },
  { items := [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64], [65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128]], room := 128, answer := (.ok (), ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128], 0)) },
  { items := [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64], [65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128]], room := 129, answer := (.ok (), ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128], 1)) }
]

/-- On each row, `Model.write` with `writeAllFixed .std` gives what the crate gave. -/
theorem writeFixed_eq : ∀ r ∈ writeFixed,
    Model.write r.items (writeAllFixed .std) ([], r.room) = r.answer := by
  decide +kernel

end Std

end Zcash.Encoding.Array.Fixture
