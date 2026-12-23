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

/-! ## The loop of `read_collected_mut`

`(0..count).map(|_| func(&mut reader)).collect()` is four pieces of the standard library, each
transcribed here: the range, `map`, the adapter that `collect` puts around an iterator of
`Result`s, and `Vec`'s `FromIterator`. The files and lines named are those of `library/` in
Rust 1.98.0. -/

/-- `Range<usize>` for a `usize` of `w` bits: the numbers from `start` up to `stop`, without
`stop`. Rust names the second field `end`. -/
structure Range (w : Nat) where
  start : Fin (2^w)
  stop : Fin (2^w)

/-- `Range::next`, `core/src/iter/range.rs:899-908`: gives `start` and steps past it, or gives
nothing once `start` has reached `stop`. -/
def Range.next {w : Nat} (r : Range w) : Option (Fin (2^w)) × Range w :=
  if h : r.start < r.stop then
    (some r.start, { r with start := ⟨r.start.val + 1, by have := r.stop.isLt; omega⟩ })
  else (none, r)

/-- `Map<Range<usize>, F>` for the closure `|_| func(&mut reader)`: the range, and the state
that the closure holds. -/
structure Map (w : Nat) (σ : Type) where
  iter : Range w
  state : σ

/-- `Map::next`, `core/src/iter/adapters/map.rs:106-108`: takes the next number of the range,
ignores it, and calls `func`. -/
def Map.next {w : Nat} {σ ε α : Type} (func : Step σ ε α) (m : Map w σ) :
    Option (Except ε α) × Map w σ :=
  match m.iter.next with
  | (none, r') => (none, { m with iter := r' })
  | (some _, r') => let (x, s') := func m.state; (some x, ⟨r', s'⟩)

/-- `GenericShunt`, the adapter inside `iter::try_process`: the iterator it wraps, and the
failure it has kept, if any. -/
structure GenericShunt (w : Nat) (σ ε : Type) where
  iter : Map w σ
  residual : Option ε

/-- `GenericShunt::next`, `core/src/iter/adapters/mod.rs:176-203`: passes a success on, and on a
failure keeps the error in `residual` and gives nothing. -/
def GenericShunt.next {w : Nat} {σ ε α : Type} (func : Step σ ε α) (g : GenericShunt w σ ε) :
    Option α × GenericShunt w σ ε :=
  match g.iter.next func with
  | (none, m') => (none, { g with iter := m' })
  | (some (.ok a), m') => (some a, { g with iter := m' })
  | (some (.error e), m') => (none, ⟨m', some e⟩)

/-- A step that gives an item has moved the range forward by one. -/
theorem GenericShunt.next_some {w : Nat} {σ ε α : Type} {func : Step σ ε α}
    {g g' : GenericShunt w σ ε} {a : α} (h : g.next func = (some a, g')) :
    g.iter.iter.start < g.iter.iter.stop ∧ g'.iter.iter.stop = g.iter.iter.stop ∧
      g'.iter.iter.start.val = g.iter.iter.start.val + 1 := by
  by_cases hlt : g.iter.iter.start < g.iter.iter.stop
  · refine ⟨hlt, ?_⟩
    simp only [GenericShunt.next, Map.next, Range.next, hlt, ↓reduceDIte] at h
    cases hf : func g.iter.state with
    | mk x s₁ =>
      rw [hf] at h
      cases x with
      | ok a₁ =>
        simp only [Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        exact ⟨rfl, rfl⟩
      | error e => simp at h
  · simp [GenericShunt.next, Map.next, Range.next, hlt] at h

/-- `Vec::from_iter`, `alloc/src/vec/spec_from_iter_nested.rs:18-43` and
`alloc/src/vec/mod.rs:4037-4059`: takes items until the iterator gives nothing, pushing each
one. The Rust takes the first item apart from the rest, to size the `Vec`. Each item taken
moves the range forward by one, so the loop ends. -/
def fromIter {w : Nat} {σ ε α : Type} (func : Step σ ε α) (g : GenericShunt w σ ε)
    (acc : List α) : List α × GenericShunt w σ ε :=
  match h : g.next func with
  | (some a, g') =>
    have : g'.iter.iter.stop.val - g'.iter.iter.start.val <
        g.iter.iter.stop.val - g.iter.iter.start.val := by
      have := GenericShunt.next_some h
      omega
    fromIter func g' (acc ++ [a])
  | (none, g') => (acc, g')
termination_by g.iter.iter.stop.val - g.iter.iter.start.val

/-! ## The four functions

`count` is a `Fin (2^w)`, a `usize` of `w` bits. The state `σ` of a reader's `func` holds the
reader and whatever `func` keeps between calls: `FnMut` allows that, and an `Fn` closure can do
it through a `Cell`. Taken as given about the caller:

1. The reader and the writer are lent (`&mut`), so the caller sees the state a call leaves.
2. Every call of `func` returns.
3. A collection takes every item it is offered, and asks for no more once it is offered none,
   so collecting is `build` on the list of items.
4. The items given to `write` come in a fixed order and end, so they are a list.
5. The `Vec` of items can be allocated, however large `count` is: memory is not modelled. -/

/-- `Array::read_collected_mut`, `src/lib.rs:313-322`. `iter::try_process`
(`core/src/iter/adapters/mod.rs:152-168`) gives the collection the items, or returns the
failure that the shunt kept. -/
def readCollectedMut {w : Nat} {σ ε α β : Type} (build : List α → β) (count : Fin (2^w))
    (func : Step σ ε α) : Step σ ε β := fun s =>
  match fromIter func ⟨⟨⟨⟨0, Nat.two_pow_pos w⟩, count⟩, s⟩, none⟩ [] with
  | (items, g) =>
    match g.residual with
    | some e => (.error e, g.iter.state)
    | none => (.ok (build items), g.iter.state)

/-- `Array::read_collected`, `src/lib.rs:300-309`. -/
def readCollected {w : Nat} {σ ε α β : Type} (build : List α → β) (count : Fin (2^w))
    (func : Step σ ε α) : Step σ ε β :=
  readCollectedMut build count func

/-- `Array::read`, `src/lib.rs:291-296`: the collection is the `Vec` of items. -/
def read {w : Nat} {σ ε α : Type} (count : Fin (2^w)) (func : Step σ ε α) : Step σ ε (List α) :=
  readCollected id count func

/-- `Iterator::try_for_each`, `core/src/iter/traits/iterator.rs:2545-2557`, over the items:
calls `f` on each in turn, and stops at the first failure. -/
def tryForEach {σ ε α : Type} (f : α → Step σ ε Unit) : List α → Step σ ε Unit
  | [], s => (.ok (), s)
  | a :: as, s =>
    match f a s with
    | (.ok (), s') => tryForEach f as s'
    | (.error e, s') => (.error e, s')

/-- `Array::write`, `src/lib.rs:326-335`. -/
def write {σ ε α : Type} (items : List α) (func : α → Step σ ε Unit) : Step σ ε Unit :=
  tryForEach func items

end Zcash.Encoding.Array.Model
