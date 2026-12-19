import Zcash.Encoding.CompactSize

/-!
# A model of CompactSize in `zcash_encoding` 0.5.1
-/

namespace Zcash.Encoding.CompactSize.Model

/-! ## Stand-ins for what the Rust calls -/

/-- The kinds of `io::Error` the five `CompactSize` functions return. -/
inductive Error where
  /-- `io::ErrorKind::UnexpectedEof`: `read_exact` asked for more bytes than are left. -/
  | unexpectedEof
  /-- `io::ErrorKind::InvalidInput`: every error the crate builds itself. -/
  | invalidInput
  deriving DecidableEq, Repr

/-- A step that reads from the bytes left and gives a value and the bytes left after it, or
fails. Stands in for a function taking `R: Read`, with a byte slice `&[u8]` as the reader. -/
abbrev Read := StateT (List UInt8) (Except Error)

/-- A step that appends to the bytes written so far, or fails. Stands in for a function taking
`W: Write`, with a growable buffer `Vec<u8>` as the writer. -/
abbrev Write := StateT (List UInt8) (Except Error)

/-- `reader.read_exact(&mut buf)` for a `buf` of `k` bytes: the next `k` bytes, or
`UnexpectedEof` when fewer are left (without `std`, `corez` 0.1.1 `src/io/impls.rs:84-92`; with
`std`, the standard library's, which returns the same). -/
def readExact (k : Nat) : Read (Vector UInt8 k) := fun bs =>
  if h : k ≤ bs.length then .ok (⟨(bs.take k).toArray, by simp; omega⟩, bs.drop k)
  else .error .unexpectedEof

/-- `writer.write_all(buf)`: appends `buf`, and never fails (without `std`, `corez` 0.1.1
`src/io/impls.rs:134-137`; with `std`, the standard library's, which does the same). -/
def writeAll (buf : List UInt8) : Write Unit := fun out => .ok ((), out ++ buf)

/-- The number whose little-endian bytes are `bs`. -/
def leNat : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leNat bs

/-- The low `k` bytes of `n`, in little-endian order. -/
def leBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => UInt8.ofNat (n % 256) :: leBytes k (n / 256)

/-- `u16::from_le_bytes`. -/
def u16FromLeBytes (bytes : Vector UInt8 2) : UInt16 := UInt16.ofNat (leNat bytes.toList)

/-- `u32::from_le_bytes`. -/
def u32FromLeBytes (bytes : Vector UInt8 4) : UInt32 := UInt32.ofNat (leNat bytes.toList)

/-- `u64::from_le_bytes`. -/
def u64FromLeBytes (bytes : Vector UInt8 8) : UInt64 := UInt64.ofNat (leNat bytes.toList)

/-- `u16::to_le_bytes`. -/
def u16ToLeBytes (n : UInt16) : List UInt8 := leBytes 2 n.toNat

/-- `u32::to_le_bytes`. -/
def u32ToLeBytes (n : UInt32) : List UInt8 := leBytes 4 n.toNat

/-- `u64::to_le_bytes`. -/
def u64ToLeBytes (n : UInt64) : List UInt8 := leBytes 8 n.toNat

/-- `<T>::try_from(n)` for an unsigned type `T` of `w` bits: `n` when it fits, else nothing. -/
def tryFromUnsigned (w : Nat) (n : UInt64) : Option (Fin (2^w)) :=
  if h : n.toNat < 2^w then some ⟨n.toNat, h⟩ else none

/-! ## The five functions

`u64::from(x)` is `x.toUInt64`. The casts `n as u8`, `n as u16` and `n as u32` are `n.toUInt8`,
`n.toUInt16` and `n.toUInt32`, which keep the low bits as the casts do. -/

/-- `MAX_COMPACT_SIZE`, `src/lib.rs:29`. -/
def MAX_COMPACT_SIZE : UInt32 := 0x02000000

/-- `CompactSize::read_unbounded`, `src/lib.rs:66-104`. -/
def readUnbounded : Read UInt64 := do
  let flagBytes ← readExact 1
  let flag := flagBytes[0]
  if flag < 253 then
    pure flag.toUInt64
  else if flag == 253 then
    let bytes ← readExact 2
    let n := u16FromLeBytes bytes
    if n < 253 then throw .invalidInput else pure n.toUInt64
  else if flag == 254 then
    let bytes ← readExact 4
    let n := u32FromLeBytes bytes
    if n < 0x10000 then throw .invalidInput else pure n.toUInt64
  else
    let bytes ← readExact 8
    let n := u64FromLeBytes bytes
    if n < 0x100000000 then throw .invalidInput else pure n

/-- `CompactSize::read`, `src/lib.rs:49-57`. -/
def read : Read UInt64 := do
  let s ← readUnbounded
  if s > MAX_COMPACT_SIZE.toUInt64 then throw .invalidInput else pure s

/-- `CompactSize::read_t`, `src/lib.rs:108-116`. `tryFrom` is `<T>::try_from`. -/
def readT {T : Type} (tryFrom : UInt64 → Option T) : Read T := do
  let n ← read
  match tryFrom n with
  | some t => pure t
  | none => throw .invalidInput

/-- `CompactSize::write_unbounded`, `src/lib.rs:138-154`. -/
def writeUnbounded (value : UInt64) : Write Unit :=
  if value < 253 then
    writeAll [value.toUInt8]
  else if value ≤ 0xFFFF then do
    writeAll [253]
    writeAll (u16ToLeBytes value.toUInt16)
  else if value ≤ 0xFFFFFFFF then do
    writeAll [254]
    writeAll (u32ToLeBytes value.toUInt32)
  else do
    writeAll [255]
    writeAll (u64ToLeBytes value)

/-- `CompactSize::write`, `src/lib.rs:123-131`. `size` is the Rust's `size as u64`, which loses
nothing when `usize` has at most 64 bits. -/
def write (size : UInt64) : Write Unit :=
  if size > MAX_COMPACT_SIZE.toUInt64 then throw .invalidInput else writeUnbounded size

end Zcash.Encoding.CompactSize.Model
