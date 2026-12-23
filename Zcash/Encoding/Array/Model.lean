import Zcash.Encoding.Array

/-!
# A model of Array in `zcash_encoding` 0.5.1
-/

namespace Zcash.Encoding.Array.Model

/-! ## Stand-ins for what the Rust calls -/

/-- The library whose reader is in use: `corez::io` or `std::io`. -/
inductive Io where
  | corez
  | std
  deriving DecidableEq, Repr

/-- The kind of `io::Error` that `read_exact` returns: `io::ErrorKind::UnexpectedEof`. -/
inductive Error where
  | unexpectedEof
  deriving DecidableEq, Repr

/-- A call that returns an `io::Result<α>` with errors of type `ε`, and may change the state `σ`
that it was lent. The state is kept when the call fails. -/
abbrev Step (σ ε α : Type) := σ → Except ε α × σ

/-- `Step` is the standard library's exception monad over its state monad, so a `Step` can be
written in `do` notation. -/
theorem step_eq (σ ε α : Type) : Step σ ε α = ExceptT ε (StateM σ) α := rfl

/-- `reader.read_exact(&mut buf)` for a `buf` of `k` bytes, with a byte slice `&[u8]` as the
reader: the next `k` bytes, or `UnexpectedEof` when fewer are left. After a failure `corez`
0.1.1 leaves the bytes untouched (`src/io/impls.rs:84-92`), and the standard library of Rust
1.98.0 leaves none. -/
def readExact (io : Io) (k : Nat) : Step (List UInt8) Error (Vector UInt8 k) := fun bs =>
  if h : k ≤ bs.length then (.ok ⟨(bs.take k).toArray, by simp; omega⟩, bs.drop k)
  else (.error .unexpectedEof, match io with | .corez => bs | .std => [])

/-- `writer.write_all(buf)`, with a `Vec<u8>` as the writer: appends `buf`, and never fails
(`corez` 0.1.1 `src/io/impls.rs:134-137`; the standard library's does the same). -/
def writeAll (buf : List UInt8) : Step (List UInt8) Error Unit := fun out => (.ok (), out ++ buf)

end Zcash.Encoding.Array.Model
