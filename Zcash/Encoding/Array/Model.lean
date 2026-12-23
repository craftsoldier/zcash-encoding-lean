import Zcash.Encoding.Array

/-!
# A model of Array in `zcash_encoding` 0.5.1

A hand transcription of `Array::read`, `Array::read_collected`, `Array::read_collected_mut` and
`Array::write`, with proofs that the transcription meets the statements in
`Zcash.Encoding.Array`.

What is proved:

- `read_eq_ok_iff`: `read` gives items and the bytes left exactly when `decode?` does.
- `readCollectedMut_eq_read`: each collecting reader is `read`, then the collection built from
  the list of items.
- `write_eq_ok`: `write` appends `encode`.
- `read_eq_error` and `write_eq_error`: what a failed read and a failed write return.

The route, for the readers:

1. The loop is written as the standard library's pieces: `Range`, `Map`, `GenericShunt`,
   `fromIter`. Transcribed, and not proved equal to the Rust.
2. `readCollectedMut_eq_countDown`: the pieces are `count` calls of the item reader in turn.
   Proved.
3. `countDown` against `decode?`, for an item reader that reads one item as `decodeItem?` does
   (`ReadsAs`). Proved.

Taken as given: that the transcription matches the Rust, and the five conditions on the caller
listed under "The four functions".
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

/-! ## How the loop runs -/

/-- `n` calls of `func` in turn: the items, or the first failure and the state it left. -/
def countDown {σ ε α : Type} (func : Step σ ε α) : Nat → Step σ ε (List α)
  | 0, s => (.ok [], s)
  | n + 1, s =>
    match func s with
    | (.error e, s') => (.error e, s')
    | (.ok a, s') =>
      match countDown func n s' with
      | (.ok as, s'') => (.ok (a :: as), s'')
      | (.error e, s'') => (.error e, s'')

/-- `GenericShunt.next` while the range has numbers left: one call of `func`. -/
private theorem GenericShunt.next_of_lt {w : Nat} {σ ε α : Type} (func : Step σ ε α)
    (g : GenericShunt w σ ε) (hlt : g.iter.iter.start < g.iter.iter.stop) :
    g.next func =
      match func g.iter.state with
      | (.ok a, s') => (some a, ⟨⟨(g.iter.iter.next).2, s'⟩, g.residual⟩)
      | (.error e, s') => (none, ⟨⟨(g.iter.iter.next).2, s'⟩, some e⟩) := by
  simp only [GenericShunt.next, Map.next, Range.next, hlt, ↓reduceDIte]
  cases hf : func g.iter.state with
  | mk x s₁ => cases x <;> rfl

/-- `GenericShunt.next` once the range is used up: nothing, and no call of `func`. -/
private theorem GenericShunt.next_of_not_lt {w : Nat} {σ ε α : Type} (func : Step σ ε α)
    (g : GenericShunt w σ ε) (hlt : ¬ g.iter.iter.start < g.iter.iter.stop) :
    g.next func = ((none : Option α), g) := by
  simp [GenericShunt.next, Map.next, Range.next, hlt]

/-- One turn of `fromIter`. -/
private theorem fromIter_unfold {w : Nat} {σ ε α : Type} (func : Step σ ε α)
    (g : GenericShunt w σ ε) (acc : List α) :
    fromIter func g acc =
      match g.next func with
      | (some a, g') => fromIter func g' (acc ++ [a])
      | (none, g') => (acc, g') := by
  rw [fromIter]
  split <;> rename_i h <;> simp [h]

/-- The loop is `count` calls of `func` in turn, stopping at the first failure. -/
theorem readCollectedMut_eq_countDown {w : Nat} {σ ε α β : Type} (build : List α → β)
    (count : Fin (2^w)) (func : Step σ ε α) (s : σ) :
    readCollectedMut build count func s =
      match countDown func count.val s with
      | (.ok as, s') => (.ok (build as), s')
      | (.error e, s') => (.error e, s') := by
  -- The same for a range of any `n` numbers and any items `acc` taken so far, where `p` is what
  -- `fromIter` gives.
  have key : ∀ (n : Nat) (r : Range w), r.stop.val - r.start.val = n → ∀ (acc : List α) (s : σ)
      (p : List α × GenericShunt w σ ε), p = fromIter func ⟨⟨r, s⟩, none⟩ acc →
      (match p.2.residual with
        | some e => ((.error e : Except ε β), p.2.iter.state)
        | none => (.ok (build p.1), p.2.iter.state)) =
      match countDown func n s with
      | (.ok as, s') => (.ok (build (acc ++ as)), s')
      | (.error e, s') => (.error e, s') := by
    intro n
    induction n with
    | zero =>
      intro r hn acc s p hp
      have hlt : ¬ r.start < r.stop := by simp [Fin.lt_def]; omega
      rw [fromIter_unfold, GenericShunt.next_of_not_lt _ _ hlt] at hp
      subst hp
      simp [countDown]
    | succ n ih =>
      intro r hn acc s p hp
      have hlt : r.start < r.stop := by simp [Fin.lt_def]; omega
      rw [fromIter_unfold, GenericShunt.next_of_lt _ _ hlt] at hp
      simp only [countDown]
      cases hf : func s with
      | mk x s₁ =>
        rw [hf] at hp
        cases x with
        | error e =>
          subst hp
          rfl
        | ok a =>
          simp only at hp
          rw [ih _ (by simp [Range.next, hlt]; omega) _ _ p hp]
          cases hc : countDown func n s₁ with
          | mk y s₂ => cases y <;> simp [hc]
  have := key count.val ⟨⟨0, Nat.two_pow_pos w⟩, count⟩ (by simp) [] s _ rfl
  simpa [readCollectedMut] using this

/-! ## The readers against `decode?` -/

/-- `func` reads one item as `decodeItem?` does, in every state `s`, from the bytes `bytes s`
that the reader holds: the same item and the same bytes left, and a failure exactly when
`decodeItem?` gives `none`. A `func` whose items depend on what it keeps between calls reads as
no `decodeItem?`. -/
structure ReadsAs {σ ε α : Type} (bytes : σ → List UInt8) (func : Step σ ε α)
    (decodeItem? : List UInt8 → Option (α × List UInt8)) : Prop where
  ok : ∀ s a rest, decodeItem? (bytes s) = some (a, rest) →
    ∃ s', func s = (.ok a, s') ∧ bytes s' = rest
  error : ∀ s, decodeItem? (bytes s) = none → ∃ e s', func s = (.error e, s')

/-- Where `decode?` gives `items` and `rest`, `n` calls of `func` give the same. -/
private theorem countDown_of_decode?_eq_some {σ ε α : Type} {bytes : σ → List UInt8}
    {func : Step σ ε α} {decodeItem? : List UInt8 → Option (α × List UInt8)}
    (h : ReadsAs bytes func decodeItem?) {n : Nat} {s : σ} {items : Vector α n}
    {rest : List UInt8} (hd : decode? decodeItem? n (bytes s) = some (items, rest)) :
    ∃ s', countDown func n s = (.ok items.toList, s') ∧ bytes s' = rest := by
  induction n generalizing s with
  | zero =>
    simp only [decode?, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    exact ⟨s, by simp [countDown], rfl⟩
  | succ n ih =>
    cases h₁ : decodeItem? (bytes s) with
    | none => simp [decode?, h₁] at hd
    | some p =>
      obtain ⟨item, r₁⟩ := p
      cases h₂ : decode? decodeItem? n r₁ with
      | none => simp [decode?, h₁, h₂] at hd
      | some q =>
        obtain ⟨tail, r₂⟩ := q
        simp only [decode?, h₁, Option.pure_def, Option.bind_eq_bind, Option.bind_some, h₂,
          Option.some.injEq, Prod.mk.injEq, Vector.mk_eq] at hd
        obtain ⟨hitems, rfl⟩ := hd
        have hlist : items.toList = item :: tail.toList := by
          have := congrArg Array.toList hitems
          simpa [Vector.toList] using this.symm
        obtain ⟨s₁, hf, hb⟩ := h.ok s item r₁ h₁
        obtain ⟨s₂, hc, hb₂⟩ := ih (s := s₁) (by rw [hb]; exact h₂)
        exact ⟨s₂, by simp [countDown, hf, hc, hlist], hb₂⟩

/-- Where `decode?` gives `none`, `n` calls of `func` fail. -/
private theorem countDown_of_decode?_eq_none {σ ε α : Type} {bytes : σ → List UInt8}
    {func : Step σ ε α} {decodeItem? : List UInt8 → Option (α × List UInt8)}
    (h : ReadsAs bytes func decodeItem?) {n : Nat} {s : σ}
    (hd : decode? decodeItem? n (bytes s) = none) :
    ∃ e s', countDown func n s = (.error e, s') := by
  induction n generalizing s with
  | zero => simp [decode?] at hd
  | succ n ih =>
    cases h₁ : decodeItem? (bytes s) with
    | none =>
      obtain ⟨e, s₁, hf⟩ := h.error s h₁
      exact ⟨e, s₁, by simp [countDown, hf]⟩
    | some p =>
      obtain ⟨item, r₁⟩ := p
      obtain ⟨s₁, hf, hb⟩ := h.ok s item r₁ h₁
      cases h₂ : decode? decodeItem? n r₁ with
      | none =>
        obtain ⟨e, s₂, hc⟩ := ih (s := s₁) (by rw [hb]; exact h₂)
        exact ⟨e, s₂, by simp [countDown, hf, hc]⟩
      | some q => simp [decode?, h₁, h₂] at hd

/-- `read_collected` passes its arguments to `read_collected_mut`. -/
theorem readCollected_eq_readCollectedMut {w : Nat} {σ ε α β : Type} (build : List α → β)
    (count : Fin (2^w)) (func : Step σ ε α) :
    readCollected build count func = readCollectedMut build count func := rfl

/-- `read` passes its arguments to `read_collected`, for the `Vec` of items. -/
theorem read_eq_readCollected {w : Nat} {σ ε α : Type} (count : Fin (2^w))
    (func : Step σ ε α) : read count func = readCollected id count func := rfl

/-- **`read_collected_mut` is `read`, then `build`.** What is proved of `read` holds of the two
collecting readers, for the list that the collection is built from. -/
theorem readCollectedMut_eq_read {w : Nat} {σ ε α β : Type} (build : List α → β)
    (count : Fin (2^w)) (func : Step σ ε α) (s : σ) :
    readCollectedMut build count func s =
      match read count func s with
      | (.ok items, s') => (.ok (build items), s')
      | (.error e, s') => (.error e, s') := by
  rw [read, readCollected, readCollectedMut_eq_countDown, readCollectedMut_eq_countDown]
  cases countDown func count.val s with
  | mk y s₂ => cases y <;> rfl

/-- **`read` is `decode?`.** For a `usize` of any width `w`, `read` gives `items` and leaves the
bytes `rest` exactly when `decode?` gives those items and `rest`, provided `func` reads one item
as `decodeItem?` does. -/
theorem read_eq_ok_iff {w : Nat} {σ ε α : Type} {bytes : σ → List UInt8} {func : Step σ ε α}
    {decodeItem? : List UInt8 → Option (α × List UInt8)} (h : ReadsAs bytes func decodeItem?)
    (count : Fin (2^w)) (s : σ) (items : List α) (rest : List UInt8) :
    (∃ s', read count func s = (.ok items, s') ∧ bytes s' = rest) ↔
      ∃ v : Vector α count.val,
        decode? decodeItem? count.val (bytes s) = some (v, rest) ∧ v.toList = items := by
  simp only [read, readCollected, readCollectedMut_eq_countDown, id]
  cases hd : decode? decodeItem? count.val (bytes s) with
  | none =>
    obtain ⟨e, s₁, hc⟩ := countDown_of_decode?_eq_none h hd
    simp [hc]
  | some p =>
    obtain ⟨v, r⟩ := p
    obtain ⟨s₁, hc, hb⟩ := countDown_of_decode?_eq_some h hd
    simp only [hc, Prod.mk.injEq, Except.ok.injEq, Option.some.injEq]
    constructor
    · rintro ⟨s', ⟨rfl, rfl⟩, rfl⟩
      exact ⟨v, ⟨rfl, hb.symm⟩, rfl⟩
    · rintro ⟨v', ⟨rfl, rfl⟩, rfl⟩
      exact ⟨s₁, ⟨rfl, rfl⟩, hb⟩

/-- A failure of `n` calls of `func` is `k` calls that succeed, then one that fails. -/
theorem countDown_eq_error {σ ε α : Type} {func : Step σ ε α} {n : Nat} {s s' : σ} {e : ε}
    (h : countDown func n s = (.error e, s')) :
    ∃ k, k < n ∧ ∃ items sk, countDown func k s = (.ok items, sk) ∧ func sk = (.error e, s') := by
  induction n generalizing s with
  | zero => simp [countDown] at h
  | succ n ih =>
    simp only [countDown] at h
    cases hf : func s with
    | mk x s₁ =>
      rw [hf] at h
      cases x with
      | error e₁ =>
        simp only [Prod.mk.injEq, Except.error.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨0, by omega, [], s, by simp [countDown], hf⟩
      | ok a =>
        simp only at h
        cases hc : countDown func n s₁ with
        | mk y s₂ =>
          rw [hc] at h
          cases y with
          | ok as => simp at h
          | error e₂ =>
            simp only [Prod.mk.injEq, Except.error.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨k, hk, items, sk, hck, hfk⟩ := ih hc
            exact ⟨k + 1, by omega, a :: items, sk, by simp [countDown, hf, hck], hfk⟩

/-- **First failed read.** When `read` fails, fewer than `count` calls of `func` succeeded in
turn and the next one failed: `read` returns that call's error and the state it left. Nothing is
assumed about `func`. -/
theorem read_eq_error {w : Nat} {σ ε α : Type} {func : Step σ ε α} {count : Fin (2^w)}
    {s s' : σ} {e : ε} (h : read count func s = (.error e, s')) :
    ∃ k, k < count.val ∧
      ∃ items sk, countDown func k s = (.ok items, sk) ∧ func sk = (.error e, s') := by
  rw [read, readCollected, readCollectedMut_eq_countDown] at h
  cases hc : countDown func count.val s with
  | mk y s₂ =>
    rw [hc] at h
    cases y with
    | ok as => simp at h
    | error e₂ =>
      simp only [Prod.mk.injEq, Except.error.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact countDown_eq_error hc

/-- With either library, `readExact` reads `k` bytes as `decodeBytes?` does. -/
theorem readsAs_readExact (io : Io) (k : Nat) :
    ReadsAs id (readExact io k) (decodeBytes? k) where
  ok := by
    intro bs a rest h
    simp only [decodeBytes?, id] at h
    split at h
    · rename_i hk
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, by simp [readExact, hk], rfl⟩
    · simp at h
  error := by
    intro bs h
    simp only [decodeBytes?, id] at h
    split at h
    · simp at h
    · rename_i hk
      exact ⟨.unexpectedEof, match io with | .corez => bs | .std => [],
        by simp [readExact, hk]⟩

/-- `read` with `readExact` as the item reader, with either library: `count` items of `k`
bytes, exactly when `decode?` gives them. -/
theorem read_readExact_eq_ok_iff {w : Nat} (io : Io) (k : Nat) (count : Fin (2^w))
    (bs rest : List UInt8) (items : List (Vector UInt8 k)) :
    read count (readExact io k) bs = (.ok items, rest) ↔
      ∃ v : Vector (Vector UInt8 k) count.val,
        decode? (decodeBytes? k) count.val bs = some (v, rest) ∧ v.toList = items := by
  have := read_eq_ok_iff (readsAs_readExact io k) count bs items rest
  simpa using this

/-! ## `write` against `encode` -/

/-- `tryForEach` is the standard library's `forM`, in the monad that `Step` is. -/
theorem tryForEach_eq_forM {σ ε α : Type} (f : α → Step σ ε Unit) (items : List α) :
    tryForEach f items = items.forM (m := ExceptT ε (StateM σ)) f := by
  funext s
  induction items generalizing s with
  | nil => rfl
  | cons a as ih =>
    simp only [tryForEach]
    show _ = (ExceptT.bind (m := StateM σ) (f a) fun _ => as.forM f) s
    simp only [ExceptT.bind, ExceptT.mk, ExceptT.bindCont, bind, StateT.bind]
    cases hf : f a s with
    | mk x s₁ =>
      cases x with
      | ok u => cases u; simpa using ih s₁
      | error e => rfl

/-- **`write` appends `encode`.** Writing `n` items succeeds and appends `encode` of them to
the bytes `written s` that the writer holds, provided that in every state each item's write
succeeds and appends that item's encoding. -/
theorem write_eq_ok {σ ε α : Type} {written : σ → List UInt8} {func : α → Step σ ε Unit}
    {encodeItem : α → List UInt8}
    (h : ∀ a s, ∃ s', func a s = (.ok (), s') ∧ written s' = written s ++ encodeItem a)
    {n : Nat} (items : Vector α n) (s : σ) :
    ∃ s', write items.toList func s = (.ok (), s') ∧
      written s' = written s ++ encode encodeItem items := by
  -- `items` is some list `l` held as a vector, and `n` is `l.length`.
  obtain ⟨⟨l⟩, rfl⟩ := items
  induction l generalizing s with
  | nil => exact ⟨s, by simp [write, tryForEach], by simp [encode]⟩
  | cons item tail ih =>
    have ih : ∀ s, ∃ s', write tail func s = (.ok (), s') ∧
        written s' = written s ++ encode encodeItem (⟨⟨tail⟩, rfl⟩ : Vector α tail.length) := ih
    obtain ⟨s₁, hf, hw⟩ := h item s
    obtain ⟨s₂, ht, hw₂⟩ := ih s₁
    refine ⟨s₂, ?_, ?_⟩
    · simp only [write] at ht
      simp [write, tryForEach, hf, ht]
    · show written s₂ = written s ++
        encode encodeItem (⟨⟨item :: tail⟩, rfl⟩ : Vector α (tail.length + 1))
      simp [hw₂, hw, encode, List.append_assoc]

/-- **First failed write.** When `write` fails, the items before some item `a` were written in
turn and the write of `a` failed: `write` returns that call's error and the state it left.
Nothing is assumed about `func`. -/
theorem write_eq_error {σ ε α : Type} {func : α → Step σ ε Unit} {items : List α} {s s' : σ}
    {e : ε} (h : write items func s = (.error e, s')) :
    ∃ pre a post sk, items = pre ++ a :: post ∧ write pre func s = (.ok (), sk) ∧
      func a sk = (.error e, s') := by
  induction items generalizing s with
  | nil => simp [write, tryForEach] at h
  | cons a as ih =>
    simp only [write, tryForEach] at h
    cases hf : func a s with
    | mk x s₁ =>
      rw [hf] at h
      cases x with
      | error e₁ =>
        simp only [Prod.mk.injEq, Except.error.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[], a, as, s, rfl, by simp [write, tryForEach], hf⟩
      | ok u =>
        cases u
        obtain ⟨pre, b, post, sk, rfl, hp, hb⟩ := ih (s := s₁) (by simpa [write] using h)
        exact ⟨a :: pre, b, post, sk, rfl, by simpa [write, tryForEach, hf] using hp, hb⟩

/-- `write` with `writeAll` as the item writer: items of `k` bytes, appended to a `Vec<u8>`. -/
theorem write_writeAll_eq {k n : Nat} (items : Vector (Vector UInt8 k) n) (out : List UInt8) :
    write items.toList (fun item => writeAll item.toList) out =
      (.ok (), out ++ encode (fun item : Vector UInt8 k => item.toList) items) := by
  obtain ⟨s', hw, hs⟩ := write_eq_ok (written := id) (func := fun item => writeAll item.toList)
    (encodeItem := fun item : Vector UInt8 k => item.toList) (fun a s => ⟨_, rfl, rfl⟩) items out
  rw [hw]
  simp only [id] at hs
  rw [hs]

/-! ## Examples -/

-- The count is 3, for a `usize` of 64 bits.

example : read (⟨3, by decide⟩ : Fin (2^64)) (readExact .corez 2) [1, 2, 3, 4, 5, 6, 7] =
    (.ok [#v[1, 2], #v[3, 4], #v[5, 6]], [7]) := by
  rw [read, readCollected, readCollectedMut_eq_countDown]; rfl

example : read (⟨3, by decide⟩ : Fin (2^64)) (readExact .std 2) [1, 2, 3, 4, 5, 6, 7] =
    (.ok [#v[1, 2], #v[3, 4], #v[5, 6]], [7]) := by
  rw [read, readCollected, readCollectedMut_eq_countDown]; rfl

-- Two items are read and the third is not: `corez` leaves the last byte, `std` leaves none.
example : read (⟨3, by decide⟩ : Fin (2^64)) (readExact .corez 2) [1, 2, 3, 4, 5] =
    (.error .unexpectedEof, [5]) := by
  rw [read, readCollected, readCollectedMut_eq_countDown]; rfl

example : read (⟨3, by decide⟩ : Fin (2^64)) (readExact .std 2) [1, 2, 3, 4, 5] =
    (.error .unexpectedEof, []) := by
  rw [read, readCollected, readCollectedMut_eq_countDown]; rfl

-- An item reader written in `do` notation: two calls of `read_exact`, giving a pair.
example : read (⟨2, by decide⟩ : Fin (2^64))
    (do let a ← readExact .corez 1; let b ← readExact .corez 1; pure (a[0], b[0]) :
      ExceptT Error (StateM (List UInt8)) (UInt8 × UInt8))
    [1, 2, 3, 4, 5] = (.ok [(1, 2), (3, 4)], [5]) := by
  rw [read, readCollected, readCollectedMut_eq_countDown]; rfl

-- Three items of 2, 1 and 0 bytes, written after the byte already in the `Vec<u8>`.
example : write [[1, 2], [3], []] (fun item : List UInt8 => writeAll item) [9] =
    (.ok (), [9, 1, 2, 3]) := rfl

end Zcash.Encoding.Array.Model
