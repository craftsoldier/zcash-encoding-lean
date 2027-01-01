import Zcash.Encoding.Vector
import Zcash.Encoding.CompactSize.Model
import Zcash.Encoding.Array.Model

/-!
# A model of Vector in `zcash_encoding` 0.5.1

A hand transcription of the nine `Vector` functions and of `CompactSize::serialized_size`, with
proofs that the transcription meets the statements in `Zcash.Encoding.Vector`.

A `Vector` function reads or writes the count and then calls `Array`'s. The count's functions
are written here a second time, with the reader and the writer as parameters: a reader is its
`read_exact` and a writer its `write_all`, each a `Step` that keeps its state when it fails.
So what a failed call leaves can be said, which `Zcash.Encoding.CompactSize.Model` does not
say. A `usize` has `w` bits. The readers need `26 ≤ w`, so that every count within the limit of
`2^25` fits it, and the writers and the size functions need `w ≤ 64`, so that the cast of a
count to 64 bits keeps it. That a size fits the `usize` is proved for `26 ≤ w`.

What is proved:

- The count.
  - `Count.readT_follows`: the second copy of the count's readers gives the value, the bytes
    left and the refusals of the first, for a reader that holds its bytes: one whose remaining
    bytes are part of its state and that fails only when too few are left, as a byte slice
    does and a socket does not. The theorems that equate a read with `decode?` or
    `decodeBytes?` are for such a reader; the failure theorems and the 4096 bound are for any.
  - `Count.write_eq_pieces`: on every writer, writing a count within the limit is `write_all`
    on at most two pieces in turn, which joined are `CompactSize.encodeBounded?` of the count.
  - `Count.write_eq`: so on a writer that appends, the count's writer appends them.
  - `Count.write_of_gt`: on any writer, a count above the limit is refused before anything is
    written. `writeSized_of_gt` and `writeBytes_of_gt` carry it to the writers.
- The three readers.
  - `read_eq_ok_iff`: `read` gives the items and the bytes left exactly when `decode?` does.
    `readCollectedMut_eq_read` carries it to the two collecting readers.
  - `read_eq_error`: a failed read is the count's failure or `Array`'s, with the state it left.
  - `read_calls_le_div`: with `b` bytes after the count and items of at least `k ≥ 1` bytes,
    the item reader is called at most `b / k + 1` times.
- `read_bytes`.
  - `readBytes_eq_ok_iff`: `readBytes` gives the bytes and the bytes left exactly when
    `decodeBytes?` does.
  - `readBytes_congr`: no request to the reader is above 4096 bytes.
  - `readChunks_eq_error_of_le`: for a count of at least 4096, when a request of 4096 bytes
    fails the loop returns that failure, so a count with too little behind it costs one
    request of that size.
  - `readBytes_readsAs`: `readBytes` can be the item reader of `read`, for a list of lists of
    bytes.
- The four writers.
  - `writeBytes_eq_pieces`: on every writer, `write_bytes` is `write_all` on the count's pieces
    and then the bytes, which joined are what `encodeBytes?` gives.
  - `writeSized_eq_pieces`: the same for `write_sized`, with every item's pieces after the
    count's, for an item function that only writes.
  - `writeSized_eq`: on a writer that appends, with an item function that always succeeds,
    `write_sized` writes the length its iterator reports, then every item yielded, whether or
    not the two agree.
  - `count_append_eq_encode?_iff`: that is what `encode?` gives exactly when they agree.
  - `write_eq_encode?`: under the same conditions `write` is `encode?`.
    `writeNonempty_eq_writeSized` carries it to `write_nonempty`.
    `writeBytes_eq_encodeBytes?`: on a writer that appends, `write_bytes` is `encodeBytes?`.
  - `writeSized_eq_error` and `writeBytes_eq_error`: a failed write, for any writer.
- The size functions.
  - `Count.serializedSize_eq_length_encode`: `serialized_size` is the length of the count's
    bytes, on every count.
  - `serializedSizeOfU8Vec_eq_length`: `serialized_size_of_u8_vec` is the length of what
    `write_bytes` writes, for a list it accepts, and fits the `usize`.

Not proved:

- What a failed read of the count leaves in the reader, and which error a short read returns.
  The examples show both for a byte slice.
- That `write` refuses where `encode?` does for an item with no encoding. An item function
  that refuses is covered only by `writeSized_eq_error`.
- Anything about a failed write beyond which call failed. A write that fails after the count
  has left a count followed by too few items, and the examples show one.
- That the size functions agree with the writers above the limit: they do not. A size is
  given for a list that the writers refuse.
- The memory `read_bytes` uses. The buffer and its growth are not in the transcription.

Taken as given: that the transcription matches the Rust, and these conditions on the caller.

- The reader or the writer is lent to the function and to the item function in turn, and
  nothing else uses it meanwhile.
- Every call of the reader, the writer and the item function returns. Both libraries retry a
  call that reports `Interrupted`, without limit.
- The iterator's `len()` returns. `ExactSizeIterator::len` panics when the iterator's two size
  bounds differ, and then nothing is written.
- The iterator yields its items in a fixed order and ends, so they are a list, and it is
  consumed by the standard `try_for_each`, as for `Array::write`.
- The collection read is built from the list of items in order, as a `Vec` is.
-/

namespace Zcash.Encoding.Vector.Model

open Zcash.Encoding.Array.Model (Step Io ReadsAs)

/-! ## Stand-ins for what the Rust calls -/

/-- A reader `R: Read`, given by its `read_exact`: for each `k`, a call that gives `k` bytes or
fails, and may change the reader's state `σ`. -/
abbrev ReadExact (σ ε : Type) := (k : Nat) → Step σ ε (Vector UInt8 k)

/-- A writer `W: Write`, given by its `write_all`: a call that takes some bytes and may change
the writer's state `σ`. -/
abbrev WriteAll (σ ε : Type) := List UInt8 → Step σ ε Unit

/-- `Ok(a)`: gives `a` and leaves the state alone. -/
def succeed {σ ε α : Type} (a : α) : Step σ ε α := fun s => (.ok a, s)

/-- `return Err(e)`: fails with `e` and leaves the state alone. -/
def fail {σ ε α : Type} (e : ε) : Step σ ε α := fun s => (.error e, s)

/-- `let a = x?; f(a)`: runs `x`, then `f` on what it gave, from the state `x` left. A failure
of `x` is returned with the state it left, and `f` is not run. -/
def andThen {σ ε α β : Type} (x : Step σ ε α) (f : α → Step σ ε β) : Step σ ε β := fun s =>
  match x s with
  | (.ok a, s') => f a s'
  | (.error e, s') => (.error e, s')

/-- A byte slice `&[u8]` as the reader, with either library (`corez` 0.1.1,
`src/io/impls.rs:84-92`; the standard library's `impl Read for &[u8]`). `unexpectedEof` is the
error that `read_exact` returns when too few bytes are left. -/
def sliceReader {ε : Type} (io : Io) (unexpectedEof : ε) : ReadExact (List UInt8) ε := fun k bs =>
  match Array.Model.readExact io k bs with
  | (.ok bytes, rest) => (.ok bytes, rest)
  | (.error _, rest) => (.error unexpectedEof, rest)

/-- A `Vec<u8>` as the writer: `write_all` appends and never fails. -/
def vecWriter {ε : Type} : WriteAll (List UInt8) ε := fun buf out => (.ok (), out ++ buf)

/-! ## The count -/

namespace Count

/-- `CompactSize::read_unbounded`, `src/lib.rs:66-104`. -/
def readUnbounded {σ ε : Type} (readExact : ReadExact σ ε) (invalidInput : ε) : Step σ ε UInt64 :=
  andThen (readExact 1) fun flagBytes =>
  let flag := flagBytes[0]
  if flag < 253 then
    succeed flag.toUInt64
  else if flag == 253 then
    andThen (readExact 2) fun bytes =>
    let n := CompactSize.Model.u16FromLeBytes bytes
    if n < 253 then fail invalidInput else succeed n.toUInt64
  else if flag == 254 then
    andThen (readExact 4) fun bytes =>
    let n := CompactSize.Model.u32FromLeBytes bytes
    if n < 0x10000 then fail invalidInput else succeed n.toUInt64
  else
    andThen (readExact 8) fun bytes =>
    let n := CompactSize.Model.u64FromLeBytes bytes
    if n < 0x100000000 then fail invalidInput else succeed n

/-- `CompactSize::read`, `src/lib.rs:49-57`. -/
def read {σ ε : Type} (readExact : ReadExact σ ε) (invalidInput : ε) : Step σ ε UInt64 :=
  andThen (readUnbounded readExact invalidInput) fun s =>
  if s > CompactSize.Model.MAX_COMPACT_SIZE.toUInt64 then fail invalidInput else succeed s

/-- `CompactSize::read_t`, `src/lib.rs:108-116`. `tryFrom` is `<T>::try_from`. -/
def readT {σ ε T : Type} (readExact : ReadExact σ ε) (invalidInput : ε)
    (tryFrom : UInt64 → Option T) : Step σ ε T :=
  andThen (read readExact invalidInput) fun n =>
  match tryFrom n with
  | some t => succeed t
  | none => fail invalidInput

/-- `CompactSize::write_unbounded`, `src/lib.rs:138-154`. -/
def writeUnbounded {σ ε : Type} (writeAll : WriteAll σ ε) (value : UInt64) : Step σ ε Unit :=
  if value < 253 then
    writeAll [value.toUInt8]
  else if value ≤ 0xFFFF then
    andThen (writeAll [253]) fun _ => writeAll (CompactSize.Model.u16ToLeBytes value.toUInt16)
  else if value ≤ 0xFFFFFFFF then
    andThen (writeAll [254]) fun _ => writeAll (CompactSize.Model.u32ToLeBytes value.toUInt32)
  else
    andThen (writeAll [255]) fun _ => writeAll (CompactSize.Model.u64ToLeBytes value)

/-- `CompactSize::write`, `src/lib.rs:123-131`, for a `usize` of `w` bits. The cast
`size as u64` is `UInt64.ofNat`, which keeps the low 64 bits as the cast does. -/
def write {σ ε : Type} (writeAll : WriteAll σ ε) (invalidInput : ε) {w : Nat} (size : Fin (2^w)) :
    Step σ ε Unit :=
  let size64 := UInt64.ofNat size.val
  if size64 > CompactSize.Model.MAX_COMPACT_SIZE.toUInt64 then fail invalidInput
  else writeUnbounded writeAll size64

end Count

/-!
## The count against the CompactSize transcription

A reader *holds its bytes* when the bytes it has yet to give are part of its state, `bytes s`,
and a request for `k` of them gives the next `k` and leaves the rest, or fails when fewer are
left: `ReadsAs bytes (readExact k) (Array.decodeBytes? k)` for every `k`. A byte slice and a
cursor hold their bytes. A socket does not, and the theorems about reading say nothing of it.
-/

/-- `x` does what the step `x'` of `Zcash.Encoding.CompactSize.Model` does on the bytes
`bytes s` that the reader holds: the same value and the same bytes left, and a failure exactly
when `x'` fails. Where `x'` fails with `InvalidInput`, `x` fails with `invalidInput`. Which
error `x` returns otherwise is the reader's. The state a failure leaves is not stated: after
a short read it is the reader's, and after a refusal the examples show it. -/
def Follows {σ ε α : Type} (bytes : σ → List UInt8) (invalidInput : ε) (x : Step σ ε α)
    (x' : CompactSize.Model.Read α) : Prop :=
  ∀ s, match x' (bytes s) with
    | .ok (a, rest) => ∃ s', x s = (.ok a, s') ∧ bytes s' = rest
    | .error e' => ∃ e s', x s = (.error e, s') ∧ (e' = .invalidInput → e = invalidInput)

section Follows
variable {σ ε α β : Type} {bytes : σ → List UInt8} {invalidInput : ε}

/-- `Ok(a)` follows `pure a`. -/
private theorem follows_succeed (a : α) :
    Follows bytes invalidInput (succeed a) (pure a : CompactSize.Model.Read α) :=
  fun s => ⟨s, rfl, rfl⟩

/-- Failing with `invalidInput` follows throwing `InvalidInput`. -/
private theorem follows_fail :
    Follows bytes invalidInput (fail invalidInput)
      (throw .invalidInput : CompactSize.Model.Read α) :=
  fun s => ⟨invalidInput, s, rfl, fun _ => rfl⟩

/-- A branch on the same condition follows, when each side does. -/
private theorem follows_ite (c : Prop) [Decidable c] {x y : Step σ ε α}
    {x' y' : CompactSize.Model.Read α} (hx : Follows bytes invalidInput x x')
    (hy : Follows bytes invalidInput y y') :
    Follows bytes invalidInput (if c then x else y) (if c then x' else y') := by
  split <;> assumption

/-- One step after another follows, when each step does. -/
private theorem follows_andThen {x : Step σ ε α} {x' : CompactSize.Model.Read α}
    {f : α → Step σ ε β} {f' : α → CompactSize.Model.Read β}
    (hx : Follows bytes invalidInput x x') (hf : ∀ a, Follows bytes invalidInput (f a) (f' a)) :
    Follows bytes invalidInput (andThen x f) (x' >>= f') := by
  intro s
  have hs := hx s
  rw [CompactSize.Model.run_bind]
  cases hx' : x' (bytes s) with
  | error e' =>
    rw [hx'] at hs
    obtain ⟨e, s', hxs, he⟩ := hs
    exact ⟨e, s', by simp [andThen, hxs], he⟩
  | ok p =>
    obtain ⟨a, rest⟩ := p
    rw [hx'] at hs
    obtain ⟨s', hxs, rfl⟩ := hs
    have := hf a s'
    simpa [andThen, hxs] using this

/-- A reader that reads `k` bytes as `Array.decodeBytes?` does follows
`CompactSize.Model.readExact`. -/
private theorem follows_readExact {readExact : ReadExact σ ε}
    (hread : ∀ k, ReadsAs bytes (readExact k) (Array.decodeBytes? k)) (k : Nat) :
    Follows bytes invalidInput (readExact k) (CompactSize.Model.readExact k) := by
  intro s
  unfold CompactSize.Model.readExact
  by_cases hk : k ≤ (bytes s).length
  · simp only [hk, ↓reduceDIte]
    exact (hread k).ok s _ _ (by simp [Array.decodeBytes?, hk])
  · simp only [hk, ↓reduceDIte]
    obtain ⟨e, s', h⟩ := (hread k).error s (by simp [Array.decodeBytes?, hk])
    exact ⟨e, s', h, by simp⟩

/-- **The count's `readT` follows `CompactSize.Model.readT`**, for a reader that holds its
bytes. -/
theorem Count.readT_follows {T : Type} {readExact : ReadExact σ ε}
    (hread : ∀ k, ReadsAs bytes (readExact k) (Array.decodeBytes? k))
    (tryFrom : UInt64 → Option T) :
    Follows bytes invalidInput (Count.readT readExact invalidInput tryFrom)
      (CompactSize.Model.readT tryFrom) := by
  have hr := follows_readExact (invalidInput := invalidInput) hread
  unfold Count.readT CompactSize.Model.readT Count.read CompactSize.Model.read
    Count.readUnbounded CompactSize.Model.readUnbounded
  refine follows_andThen (follows_andThen (follows_andThen (hr 1) fun flagBytes => ?_)
    fun s => follows_ite _ follows_fail (follows_succeed s)) fun n => ?_
  · refine follows_ite _ (follows_succeed _) (follows_ite _ ?_ (follows_ite _ ?_ ?_))
    · exact follows_andThen (hr 2) fun _ => follows_ite _ follows_fail (follows_succeed _)
    · exact follows_andThen (hr 4) fun _ => follows_ite _ follows_fail (follows_succeed _)
    · exact follows_andThen (hr 8) fun _ => follows_ite _ follows_fail (follows_succeed _)
  · cases tryFrom n with
    | some t => exact follows_succeed t
    | none => exact follows_fail

end Follows

/-- With either library, a byte slice reads `k` bytes as `Array.decodeBytes?` does. -/
theorem sliceReader_readsAs {ε : Type} (io : Io) (unexpectedEof : ε) (k : Nat) :
    ReadsAs id (sliceReader io unexpectedEof k) (Array.decodeBytes? k) where
  ok := by
    intro bs a rest h
    obtain ⟨s', hs, hb⟩ := (Array.Model.readsAs_readExact io k).ok bs a rest h
    exact ⟨s', by simp [sliceReader, hs], hb⟩
  error := by
    intro bs h
    obtain ⟨e, s', hs⟩ := (Array.Model.readsAs_readExact io k).error bs h
    exact ⟨unexpectedEof, s', by simp [sliceReader, hs]⟩

/-- The writer appends: in every state, `write_all` succeeds and adds its bytes to the end of
the bytes `written s` that the writer holds. A `Vec<u8>` is such a writer. -/
def Appends {σ ε : Type} (written : σ → List UInt8) (writeAll : WriteAll σ ε) : Prop :=
  ∀ buf s, ∃ s', writeAll buf s = (.ok (), s') ∧ written s' = written s ++ buf

/-- A `Vec<u8>` appends. -/
theorem appends_vecWriter {ε : Type} : Appends id (vecWriter (ε := ε)) :=
  fun _ _ => ⟨_, rfl, rfl⟩

/-- On a writer that appends, `writeUnbounded` succeeds and leaves what
`CompactSize.Model.writeUnbounded` leaves. -/
private theorem Count.writeUnbounded_follows {σ ε : Type} {written : σ → List UInt8}
    {writeAll : WriteAll σ ε} (happ : Appends written writeAll) (value : UInt64) (s : σ) :
    ∃ s', Count.writeUnbounded writeAll value s = (.ok (), s') ∧
      CompactSize.Model.writeUnbounded value (written s) = .ok ((), written s') := by
  unfold Count.writeUnbounded CompactSize.Model.writeUnbounded
  -- One call of `write_all`.
  have one (buf : List UInt8) : ∃ s', writeAll buf s = (.ok (), s') ∧
      CompactSize.Model.writeAll buf (written s) = .ok ((), written s') := by
    obtain ⟨s', h, hw⟩ := happ buf s
    exact ⟨s', h, by rw [hw]; rfl⟩
  -- Two calls: the marker byte, then the number.
  have two (marker : UInt8) (buf : List UInt8) :
      ∃ s', andThen (writeAll [marker]) (fun _ => writeAll buf) s = (.ok (), s') ∧
        (CompactSize.Model.writeAll [marker] >>= fun _ => CompactSize.Model.writeAll buf)
          (written s) = .ok ((), written s') := by
    obtain ⟨s₁, h₁, hw₁⟩ := happ [marker] s
    obtain ⟨s₂, h₂, hw₂⟩ := happ buf s₁
    refine ⟨s₂, by simp [andThen, h₁, h₂], ?_⟩
    rw [CompactSize.Model.run_bind, hw₂, hw₁]
    rfl
  split
  · exact one _
  · split
    · exact two _ _
    · split
      · exact two _ _
      · exact two _ _

/-- **A count above the limit is refused before anything is written**, for a `usize` of at
most 64 bits and any writer: `write` fails with `invalidInput` and the writer's state is as it
was. -/
theorem Count.write_of_gt {σ ε : Type} (writeAll : WriteAll σ ε) (invalidInput : ε) {w : Nat}
    (hw : w ≤ 64) (size : Fin (2^w)) (hgt : CompactSize.MAX_COMPACT_SIZE < size.val) (s : σ) :
    Count.write writeAll invalidInput size s = (.error invalidInput, s) := by
  have hlt : size.val < 2^64 :=
    Nat.lt_of_lt_of_le size.isLt (Nat.pow_le_pow_right (by decide) hw)
  have hcast : (UInt64.ofNat size.val).toNat = size.val := by
    simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
  have hcond : UInt64.ofNat size.val > CompactSize.Model.MAX_COMPACT_SIZE.toUInt64 := by
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hcast]
    simpa [CompactSize.Model.MAX_COMPACT_SIZE, CompactSize.MAX_COMPACT_SIZE] using hgt
  simp [Count.write, hcond, fail]

/-- Calls on a `Vec<u8>` add every piece in order. -/
private theorem tryForEach_vecWriter {ε : Type} (pieces : List (List UInt8)) (out : List UInt8) :
    Array.Model.tryForEach (vecWriter (ε := ε)) pieces out = (.ok (), out ++ pieces.flatten) := by
  induction pieces generalizing out with
  | nil => simp [Array.Model.tryForEach]
  | cons p ps ih => simp [Array.Model.tryForEach, vecWriter, ih]

/-- **What the count's writer gives to `write_all`.** For a `usize` of at most 64 bits and a
count within the limit, there are at most two pieces, which joined are the count's bytes, and
on every writer `write` is `write_all` on each piece in turn, stopping at the first failure.
So a writer on which those calls succeed has been given the count's bytes, and a failed write
of the count is the first of those calls to fail. -/
theorem Count.write_eq_pieces {w : Nat} (hw : w ≤ 64) (size : Fin (2^w)) {enc : List UInt8}
    (h : CompactSize.encodeBounded? size.val = some enc) :
    ∃ pieces : List (List UInt8), pieces.flatten = enc ∧ pieces.length ≤ 2 ∧
      ∀ {σ ε : Type} (writeAll : WriteAll σ ε) (invalidInput : ε),
        Count.write writeAll invalidInput size = Array.Model.tryForEach writeAll pieces := by
  -- One `write_all`, or two in turn, are `tryForEach` on one piece or two.
  have one {σ ε : Type} (writeAll : WriteAll σ ε) (p : List UInt8) :
      writeAll p = Array.Model.tryForEach writeAll [p] := by
    funext s
    simp only [Array.Model.tryForEach]
    cases writeAll p s with
    | mk y s₁ => cases y <;> rfl
  have two {σ ε : Type} (writeAll : WriteAll σ ε) (p q : List UInt8) :
      andThen (writeAll p) (fun _ => writeAll q) = Array.Model.tryForEach writeAll [p, q] := by
    funext s
    simp only [Array.Model.tryForEach, andThen]
    cases writeAll p s with
    | mk y s₁ =>
      cases y with
      | error e => rfl
      | ok u =>
        cases hq : writeAll q s₁ with
        | mk z s₂ => cases z <;> simp [hq]
  -- The count is within the limit, so `write` is `writeUnbounded` on the count as 64 bits.
  have hle : size.val ≤ CompactSize.MAX_COMPACT_SIZE := by
    by_cases hle : size.val ≤ CompactSize.MAX_COMPACT_SIZE
    · exact hle
    · simp [CompactSize.encodeBounded?, hle] at h
  have hlt : size.val < 2^64 :=
    Nat.lt_of_lt_of_le size.isLt (Nat.pow_le_pow_right (by decide) hw)
  have hcast : (UInt64.ofNat size.val).toNat = size.val := by
    simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
  have hnot : ¬ UInt64.ofNat size.val > CompactSize.Model.MAX_COMPACT_SIZE.toUInt64 := by
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hcast]
    simpa [CompactSize.Model.MAX_COMPACT_SIZE, CompactSize.MAX_COMPACT_SIZE] using hle
  have hwrite {σ ε : Type} (writeAll : WriteAll σ ε) (invalidInput : ε) :
      Count.write writeAll invalidInput size =
        Count.writeUnbounded writeAll (UInt64.ofNat size.val) := by
    simp [Count.write, hnot]
  -- The pieces, whichever row of the encoding the count is in.
  have hpieces : ∃ pieces : List (List UInt8), pieces.length ≤ 2 ∧
      ∀ {σ ε : Type} (writeAll : WriteAll σ ε),
        Count.writeUnbounded writeAll (UInt64.ofNat size.val) =
          Array.Model.tryForEach writeAll pieces := by
    unfold Count.writeUnbounded
    split
    · exact ⟨[_], by simp, fun writeAll => one writeAll _⟩
    · split
      · exact ⟨[_, _], by simp, fun writeAll => two writeAll _ _⟩
      · split
        · exact ⟨[_, _], by simp, fun writeAll => two writeAll _ _⟩
        · exact ⟨[_, _], by simp, fun writeAll => two writeAll _ _⟩
  obtain ⟨pieces, hlen, hp⟩ := hpieces
  refine ⟨pieces, ?_, hlen, fun writeAll invalidInput => by rw [hwrite, hp]⟩
  -- On a `Vec` the pieces are appended, and `CompactSize.Model.write` says what is appended.
  obtain ⟨s', hs, hm⟩ := Count.writeUnbounded_follows (appends_vecWriter (ε := Unit))
    (UInt64.ofNat size.val) []
  rw [hp, tryForEach_vecWriter] at hs
  have hmw := CompactSize.Model.write_eq_encodeBounded? (UInt64.ofNat size.val) []
  rw [hcast, h] at hmw
  simp only [CompactSize.Model.write, hnot, ↓reduceIte] at hmw
  simp only [id] at hm
  rw [hm] at hmw
  simp only [Prod.mk.injEq, true_and, List.nil_append] at hs
  rw [hs]
  simpa using hmw

/-- **The count's `write` is `encodeBounded?`**, for a `usize` of at most 64 bits and a writer
that appends: it adds what `encodeBounded?` gives, and refuses with `invalidInput`, nothing
written, exactly the counts `encodeBounded?` refuses. -/
theorem Count.write_eq {σ ε : Type} {written : σ → List UInt8} {writeAll : WriteAll σ ε}
    {invalidInput : ε} {w : Nat} (hw : w ≤ 64) (happ : Appends written writeAll)
    (size : Fin (2^w)) (s : σ) :
    match CompactSize.encodeBounded? size.val with
    | some enc => ∃ s', Count.write writeAll invalidInput size s = (.ok (), s') ∧
        written s' = written s ++ enc
    | none => Count.write writeAll invalidInput size s = (.error invalidInput, s) := by
  have hlt : size.val < 2^64 :=
    Nat.lt_of_lt_of_le size.isLt (Nat.pow_le_pow_right (by decide) hw)
  have hcast : (UInt64.ofNat size.val).toNat = size.val := by
    simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
  have hcond : UInt64.ofNat size.val > CompactSize.Model.MAX_COMPACT_SIZE.toUInt64 ↔
      ¬ size.val ≤ CompactSize.MAX_COMPACT_SIZE := by
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hcast]
    simp [CompactSize.Model.MAX_COMPACT_SIZE, CompactSize.MAX_COMPACT_SIZE]
  have hm := CompactSize.Model.write_eq_encodeBounded? (UInt64.ofNat size.val) (written s)
  rw [hcast] at hm
  unfold Count.write
  by_cases hle : size.val ≤ CompactSize.MAX_COMPACT_SIZE
  · have hnot : ¬ UInt64.ofNat size.val > CompactSize.Model.MAX_COMPACT_SIZE.toUInt64 := by
      rw [hcond]; simpa using hle
    obtain ⟨s', hs, hf⟩ := Count.writeUnbounded_follows happ (UInt64.ofNat size.val) s
    simp only [CompactSize.encodeBounded?, hle, ↓reduceDIte, hnot, ↓reduceIte] at hm ⊢
    refine ⟨s', hs, ?_⟩
    simp only [CompactSize.Model.write, hnot, ↓reduceIte, hf] at hm
    simpa using hm
  · have hgt : UInt64.ofNat size.val > CompactSize.Model.MAX_COMPACT_SIZE.toUInt64 :=
      hcond.mpr hle
    simp [CompactSize.encodeBounded?, hle, hgt, fail]

/-! ## The three readers -/

/-- `Vector::read_collected_mut`, `src/lib.rs:214-223`: the count as a `usize` of `w` bits, then
`Array::read_collected_mut`. `build` makes the collection from the list of items. -/
def readCollectedMut {σ ε α β : Type} (w : Nat) (build : List α → β) (readExact : ReadExact σ ε)
    (invalidInput : ε) (func : Step σ ε α) : Step σ ε β :=
  andThen (Count.readT readExact invalidInput (CompactSize.Model.tryFromUnsigned w)) fun count =>
    Array.Model.readCollectedMut build count func

/-- `Vector::read_collected`, `src/lib.rs:205-210`. -/
def readCollected {σ ε α β : Type} (w : Nat) (build : List α → β) (readExact : ReadExact σ ε)
    (invalidInput : ε) (func : Step σ ε α) : Step σ ε β :=
  readCollectedMut w build readExact invalidInput func

/-- `Vector::read`, `src/lib.rs:176-181`: the collection is the `Vec` of items. -/
def read {σ ε α : Type} (w : Nat) (readExact : ReadExact σ ε) (invalidInput : ε)
    (func : Step σ ε α) : Step σ ε (List α) :=
  readCollected w id readExact invalidInput func

/-! ## The readers against `decode?` -/

section Readers
variable {σ ε α β : Type} {bytes : σ → List UInt8} {readExact : ReadExact σ ε}
  {invalidInput : ε}

/-- The count is read as `CompactSize.decodeBoundedAs?` reads it, by any reader that reads `k`
bytes as `Array.decodeBytes?` does. -/
theorem Count.readT_readsAs (w : Nat)
    (hread : ∀ k, ReadsAs bytes (readExact k) (Array.decodeBytes? k)) :
    ReadsAs bytes (Count.readT readExact invalidInput (CompactSize.Model.tryFromUnsigned w))
      (CompactSize.decodeBoundedAs? w) := by
  have hf := Count.readT_follows (invalidInput := invalidInput) hread
    (CompactSize.Model.tryFromUnsigned w)
  have hm := fun s => CompactSize.Model.readT_eq_decodeBoundedAs? w (bytes s)
  constructor
  · intro s n rest hd
    have hs := hf s
    have hms := hm s
    rw [hd] at hms
    cases hr : CompactSize.Model.readT (CompactSize.Model.tryFromUnsigned w) (bytes s) with
    | error e => rw [hr] at hms; simp [Except.toOption] at hms
    | ok p =>
      obtain ⟨m, r⟩ := p
      rw [hr] at hms hs
      simp only [Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hms
      obtain ⟨hv, rfl⟩ := hms
      obtain rfl : m = n := Fin.ext hv
      exact hs
  · intro s hd
    have hs := hf s
    have hms := hm s
    rw [hd] at hms
    cases hr : CompactSize.Model.readT (CompactSize.Model.tryFromUnsigned w) (bytes s) with
    | ok p => rw [hr] at hms; simp [Except.toOption] at hms
    | error e =>
      rw [hr] at hs
      obtain ⟨e', s', h, _⟩ := hs
      exact ⟨e', s', h⟩

/-- `read_collected` passes its arguments to `read_collected_mut`. -/
theorem readCollected_eq_readCollectedMut (w : Nat) (build : List α → β) (func : Step σ ε α) :
    readCollected w build readExact invalidInput func =
      readCollectedMut w build readExact invalidInput func := rfl

/-- `read` passes its arguments to `read_collected`, for the `Vec` of items. -/
theorem read_eq_readCollected (w : Nat) (func : Step σ ε α) :
    read w readExact invalidInput func = readCollected w id readExact invalidInput func := rfl

/-- **`read_collected_mut` is `read`, then `build`.** What is proved of `read` holds of the two
collecting readers, for the list that the collection is built from. -/
theorem readCollectedMut_eq_read (w : Nat) (build : List α → β) (func : Step σ ε α) (s : σ) :
    readCollectedMut w build readExact invalidInput func s =
      match read w readExact invalidInput func s with
      | (.ok items, s') => (.ok (build items), s')
      | (.error e, s') => (.error e, s') := by
  simp only [read, readCollected, readCollectedMut, andThen]
  cases Count.readT readExact invalidInput (CompactSize.Model.tryFromUnsigned w) s with
  | mk y s₁ =>
    cases y with
    | error e => rfl
    | ok count =>
      simp only [Array.Model.readCollectedMut_eq_read build count func s₁]
      rfl

/-- `read` is the count, then `Array`'s `read` with that count. -/
theorem read_eq_andThen (w : Nat) (func : Step σ ε α) :
    read w readExact invalidInput func =
      andThen (Count.readT readExact invalidInput (CompactSize.Model.tryFromUnsigned w))
        fun count => Array.Model.read count func := rfl

/-- `read` is the count, then that many calls of `func` in turn, stopping at the first failure. -/
theorem read_eq_countDown (w : Nat) (func : Step σ ε α) (s : σ) :
    read w readExact invalidInput func s =
      match Count.readT readExact invalidInput (CompactSize.Model.tryFromUnsigned w) s with
      | (.ok count, s₁) => Array.Model.countDown func count.val s₁
      | (.error e, s₁) => (.error e, s₁) := by
  rw [read_eq_andThen]
  unfold andThen
  cases Count.readT readExact invalidInput (CompactSize.Model.tryFromUnsigned w) s with
  | mk y s₁ =>
    cases y with
    | error e => rfl
    | ok count =>
      simp only [Array.Model.read, Array.Model.readCollected,
        Array.Model.readCollectedMut_eq_countDown]
      cases Array.Model.countDown func count.val s₁ with
      | mk z s₂ => cases z <;> rfl

/-- A count read as a `usize` is the count that `decodeBounded?` reads. -/
private theorem decodeBounded?_of_decodeBoundedAs? {w : Nat} {bs r : List UInt8} {n : Fin (2^w)}
    (ha : CompactSize.decodeBoundedAs? w bs = some (n, r)) :
    ∃ m, CompactSize.decodeBounded? bs = some (m, r) ∧ m.val = n.val := by
  unfold CompactSize.decodeBoundedAs? at ha
  split at ha
  · rename_i m r' hm
    split at ha
    · simp only [Option.some.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl⟩ := ha
      exact ⟨m, hm, rfl⟩
    · simp at ha
  · simp at ha

/-- **`read` is `decode?`.** For a `usize` of at least 26 bits, `read` gives `items` and leaves
the bytes `rest` exactly when `decode?` gives those items and `rest`, provided the reader reads
`k` bytes as `Array.decodeBytes?` does and `func` reads one item as `decodeItem?` does. -/
theorem read_eq_ok_iff {w : Nat} (hw : 26 ≤ w) {func : Step σ ε α}
    {decodeItem? : List UInt8 → Option (α × List UInt8)}
    (hread : ∀ k, ReadsAs bytes (readExact k) (Array.decodeBytes? k))
    (h : ReadsAs bytes func decodeItem?) (s : σ) (items : List α) (rest : List UInt8) :
    (∃ s', read w readExact invalidInput func s = (.ok items, s') ∧ bytes s' = rest) ↔
      decode? decodeItem? (bytes s) = some (items, rest) := by
  have hcount := Count.readT_readsAs (invalidInput := invalidInput) w hread
  rw [read_eq_andThen]
  unfold andThen decode?
  cases ha : CompactSize.decodeBoundedAs? w (bytes s) with
  | none =>
    -- The count is refused: `read` fails, and `decode?` gives nothing.
    obtain ⟨e, s₁, hc⟩ := hcount.error s ha
    rw [(CompactSize.decodeBoundedAs?_eq_none_iff hw).mp ha]
    simp [hc]
  | some p =>
    obtain ⟨n, r⟩ := p
    obtain ⟨s₁, hc, hb⟩ := hcount.ok s n r ha
    -- `decodeBounded?` reads the same count.
    have hbounded := decodeBounded?_of_decodeBoundedAs? ha
    obtain ⟨⟨mv, hmv⟩, hm, hmn⟩ := hbounded
    simp only at hmn
    subst hmn
    have hr := Array.Model.read_eq_ok_iff h n s₁ items rest
    rw [hb] at hr
    simp only [hc, hm]
    constructor
    · intro hx
      obtain ⟨v, hv, rfl⟩ := hr.mp hx
      simp [hv]
    · intro hx
      cases hd : Array.decode? decodeItem? n.val r with
      | none => rw [hd] at hx; simp at hx
      | some q =>
        rw [hd] at hx
        simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        exact hr.mpr ⟨q.1, by rw [hd], rfl⟩

/-- `read` from a byte slice, with either library: the items and the bytes left, exactly when
`decode?` gives them. -/
theorem read_sliceReader_eq_ok_iff {w : Nat} (hw : 26 ≤ w) (io : Io) (unexpectedEof : ε)
    {func : Step (List UInt8) ε α} {decodeItem? : List UInt8 → Option (α × List UInt8)}
    (h : ReadsAs id func decodeItem?) (bs : List UInt8) (items : List α) (rest : List UInt8) :
    read w (sliceReader io unexpectedEof) invalidInput func bs = (.ok items, rest) ↔
      decode? decodeItem? bs = some (items, rest) := by
  have := read_eq_ok_iff (invalidInput := invalidInput) hw
    (sliceReader_readsAs io unexpectedEof) h bs items rest
  simpa using this

/-- **A failed read.** When `read` fails, either reading the count failed, or the count was read
and `Array`'s `read` with that count failed: `read` returns that error and the state it left.
Nothing is assumed about the reader or `func`. `Array.Model.read_eq_error` says which call of
`func` it was. -/
theorem read_eq_error {w : Nat} {func : Step σ ε α} {s s' : σ} {e : ε}
    (h : read w readExact invalidInput func s = (.error e, s')) :
    Count.readT readExact invalidInput (CompactSize.Model.tryFromUnsigned w) s = (.error e, s') ∨
      ∃ count s₁,
        Count.readT readExact invalidInput (CompactSize.Model.tryFromUnsigned w) s
          = (.ok count, s₁) ∧
        Array.Model.read count func s₁ = (.error e, s') := by
  rw [read_eq_andThen] at h
  unfold andThen at h
  cases hc : Count.readT readExact invalidInput (CompactSize.Model.tryFromUnsigned w) s with
  | mk y s₁ =>
    rw [hc] at h
    cases y with
    | error e₁ => exact .inl (by simpa using h)
    | ok count => exact .inr ⟨count, s₁, rfl, by simpa using h⟩

/-- `n` calls of `func` that succeed take at least `n * k` bytes, when each call that succeeds
takes at least `k`. -/
theorem length_add_mul_le_of_countDown_eq_ok {func : Step σ ε α} {k : Nat}
    (hitem : ∀ s a s', func s = (.ok a, s') → (bytes s').length + k ≤ (bytes s).length)
    {n : Nat} {s s' : σ} {items : List α}
    (h : Array.Model.countDown func n s = (.ok items, s')) :
    (bytes s').length + n * k ≤ (bytes s).length := by
  induction n generalizing s items with
  | zero =>
    simp only [Array.Model.countDown, Prod.mk.injEq, Except.ok.injEq] at h
    obtain ⟨_, rfl⟩ := h
    omega
  | succ n ih =>
    simp only [Array.Model.countDown] at h
    cases hf : func s with
    | mk y s₁ =>
      rw [hf] at h
      cases y with
      | error e => simp at h
      | ok a =>
        simp only at h
        cases hc : Array.Model.countDown func n s₁ with
        | mk z s₂ =>
          rw [hc] at h
          cases z with
          | error e => simp at h
          | ok as =>
            simp only [Prod.mk.injEq, Except.ok.injEq] at h
            obtain ⟨_, rfl⟩ := h
            have h₁ := hitem s a s₁ hf
            have h₂ := ih hc
            rw [Nat.add_mul]
            omega

/-- **Work bounded by the bytes given.** After the count, with `b` bytes left and each item
taking at least `k ≥ 1` bytes: a read that succeeds has a count of at most `b / k`, and a read
that fails has made at most `b / k` calls of `func` that succeeded before the one that failed.
So `func` is called at most `b / k + 1` times, whatever the count says. -/
theorem calls_le_div {w : Nat} {func : Step σ ε α} {k : Nat} (hk : 1 ≤ k)
    (hitem : ∀ s a s', func s = (.ok a, s') → (bytes s').length + k ≤ (bytes s).length)
    (count : Fin (2^w)) (s : σ) :
    (∀ items s', Array.Model.read count func s = (.ok items, s') →
        count.val ≤ (bytes s).length / k) ∧
      (∀ e s', Array.Model.read count func s = (.error e, s') →
        ∃ j, j ≤ (bytes s).length / k ∧ j < count.val ∧ ∃ items sj,
          Array.Model.countDown func j s = (.ok items, sj) ∧ func sj = (.error e, s')) := by
  constructor
  · intro items s' h
    rw [Array.Model.read, Array.Model.readCollected,
      Array.Model.readCollectedMut_eq_countDown] at h
    cases hc : Array.Model.countDown func count.val s with
    | mk y s₂ =>
      rw [hc] at h
      cases y with
      | error e => simp at h
      | ok as =>
        have := length_add_mul_le_of_countDown_eq_ok hitem hc
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  · intro e s' h
    obtain ⟨j, hj, items, sj, hc, hf⟩ := Array.Model.read_eq_error h
    have := length_add_mul_le_of_countDown_eq_ok hitem hc
    exact ⟨j, (Nat.le_div_iff_mul_le (by omega)).mpr (by omega), hj, items, sj, hc, hf⟩

/-- **`read` calls the item reader at most `b / k + 1` times**, with `b` bytes left once the
count is read and items of at least `k ≥ 1` bytes: `calls_le_div`, for `read` itself. -/
theorem read_calls_le_div {w : Nat} {func : Step σ ε α} {k : Nat} (hk : 1 ≤ k)
    (hitem : ∀ s a s', func s = (.ok a, s') → (bytes s').length + k ≤ (bytes s).length)
    {s s₁ : σ} {count : Fin (2^w)}
    (hc : Count.readT readExact invalidInput (CompactSize.Model.tryFromUnsigned w) s
      = (.ok count, s₁)) :
    (∀ items s', read w readExact invalidInput func s = (.ok items, s') →
        count.val ≤ (bytes s₁).length / k) ∧
      (∀ e s', read w readExact invalidInput func s = (.error e, s') →
        ∃ j, j ≤ (bytes s₁).length / k ∧ j < count.val ∧ ∃ items sj,
          Array.Model.countDown func j s₁ = (.ok items, sj) ∧ func sj = (.error e, s')) := by
  have hread : read w readExact invalidInput func s = Array.Model.read count func s₁ := by
    rw [read_eq_andThen]
    simp [andThen, hc]
  rw [hread]
  exact calls_le_div hk hitem count s₁

end Readers

/-! ## `read_bytes` -/

/-- `BYTE_VECTOR_READ_CHUNK_LEN`, `src/lib.rs:35`. -/
def BYTE_VECTOR_READ_CHUNK_LEN : Nat := 4096

/-- The loop of `Vector::read_bytes`, `src/lib.rs:194-199`: while fewer than `count` bytes are
held, asks `read_exact` for the bytes still missing, or for `BYTE_VECTOR_READ_CHUNK_LEN` of them
if more are missing, and adds them to `bytes`. The buffer the Rust reads into, and how it
grows, are not in the transcription. -/
def readChunks {σ ε : Type} (readExact : ReadExact σ ε) (count : Nat) (bytes : List UInt8) :
    Step σ ε (List UInt8) := fun s =>
  if _h : bytes.length < count then
    match readExact (min (count - bytes.length) BYTE_VECTOR_READ_CHUNK_LEN) s with
    | (.ok chunk, s') => readChunks readExact count (bytes ++ chunk.toList) s'
    | (.error e, s') => (.error e, s')
  else (.ok bytes, s)
termination_by count - bytes.length
decreasing_by
  have hlen : chunk.toList.length = min (count - bytes.length) BYTE_VECTOR_READ_CHUNK_LEN := by
    simp
  rw [List.length_append, hlen]
  simp only [BYTE_VECTOR_READ_CHUNK_LEN]
  omega

/-- `Vector::read_bytes`, `src/lib.rs:191-201`: the count as a `usize` of `w` bits, then the
loop, starting with no bytes. -/
def readBytes {σ ε : Type} (w : Nat) (readExact : ReadExact σ ε) (invalidInput : ε) :
    Step σ ε (List UInt8) :=
  andThen (Count.readT readExact invalidInput (CompactSize.Model.tryFromUnsigned w)) fun count =>
    readChunks readExact count.val []

section ReadBytes
variable {σ ε : Type} {bytes : σ → List UInt8} {readExact : ReadExact σ ε} {invalidInput : ε}

/-- One request that can be met: the reader gives the next `c` bytes and leaves the rest. -/
private theorem readExact_of_le (hread : ∀ k, ReadsAs bytes (readExact k) (Array.decodeBytes? k))
    (c : Nat) (s : σ) (h : c ≤ (bytes s).length) :
    ∃ chunk s₁, readExact c s = (.ok chunk, s₁) ∧ chunk.toList = (bytes s).take c ∧
      bytes s₁ = (bytes s).drop c := by
  obtain ⟨s₁, hr, hb⟩ := (hread c).ok s ⟨((bytes s).take c).toArray, by simp; omega⟩
    ((bytes s).drop c) (by simp [Array.decodeBytes?, h])
  exact ⟨_, s₁, hr, rfl, hb⟩

/-- One request that cannot be met: the reader fails. -/
private theorem readExact_of_not_le
    (hread : ∀ k, ReadsAs bytes (readExact k) (Array.decodeBytes? k))
    (c : Nat) (s : σ) (h : ¬ c ≤ (bytes s).length) : ∃ e s₁, readExact c s = (.error e, s₁) :=
  (hread c).error s (by simp [Array.decodeBytes?, h])

/-- The loop, when `d` bytes are still missing: with at least `d` bytes left it adds the next
`d` and leaves the rest; with fewer it fails. -/
private theorem readChunks_of_missing
    (hread : ∀ k, ReadsAs bytes (readExact k) (Array.decodeBytes? k)) (count : Nat) :
    ∀ (d : Nat) (acc : List UInt8) (s : σ), count - acc.length = d →
      (d ≤ (bytes s).length → ∃ s', readChunks readExact count acc s =
          (.ok (acc ++ (bytes s).take d), s') ∧ bytes s' = (bytes s).drop d) ∧
      (¬ d ≤ (bytes s).length → ∃ e s', readChunks readExact count acc s = (.error e, s')) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro acc s hd
    rw [readChunks]
    by_cases hlt : acc.length < count
    · -- Bytes are missing: one chunk is asked for, of at least one byte and at most `d`.
      simp only [hlt, ↓reduceDIte]
      have hc1 : 1 ≤ min (count - acc.length) BYTE_VECTOR_READ_CHUNK_LEN := by
        simp only [BYTE_VECTOR_READ_CHUNK_LEN]; omega
      have hcd : min (count - acc.length) BYTE_VECTOR_READ_CHUNK_LEN ≤ d := by omega
      by_cases hfit : min (count - acc.length) BYTE_VECTOR_READ_CHUNK_LEN ≤ (bytes s).length
      · -- The chunk is read; the loop goes on with the rest missing.
        obtain ⟨chunk, s₁, hr, hch, hb⟩ := readExact_of_le hread _ s hfit
        simp only [hr, hch]
        have hrec := ih (d - min (count - acc.length) BYTE_VECTOR_READ_CHUNK_LEN) (by omega)
          (acc ++ (bytes s).take (min (count - acc.length) BYTE_VECTOR_READ_CHUNK_LEN)) s₁
          (by simp only [List.length_append, List.length_take]; omega)
        rw [hb] at hrec
        simp only [List.length_drop] at hrec
        constructor
        · intro hle
          obtain ⟨s', h, hb'⟩ := hrec.1 (Nat.sub_le_sub_right hle _)
          refine ⟨s', ?_, ?_⟩
          · rw [h, List.append_assoc, ← List.take_add, Nat.add_sub_cancel' hcd]
          · rw [hb', List.drop_drop]
            rw [Nat.add_sub_cancel' hcd]
        · intro hle
          refine hrec.2 fun hx => hle ?_
          have := Nat.add_le_add_right hx (min (count - acc.length) BYTE_VECTOR_READ_CHUNK_LEN)
          rwa [Nat.sub_add_cancel hcd, Nat.sub_add_cancel hfit] at this
      · -- The chunk cannot be read: the loop fails with the reader's error.
        obtain ⟨e, s₁, hr⟩ := readExact_of_not_le hread _ s hfit
        simp only [hr]
        exact ⟨fun hle => absurd (Nat.le_trans hcd hle) hfit, fun _ => ⟨e, s₁, rfl⟩⟩
    · -- Nothing is missing: the bytes held are the answer.
      have hd0 : d = 0 := by omega
      subst hd0
      simp only [hlt, ↓reduceDIte]
      exact ⟨fun _ => ⟨s, by simp, by simp⟩, fun h => absurd (Nat.zero_le _) h⟩

/-- **`read_bytes` is `decodeBytes?`.** For a `usize` of at least 26 bits, `readBytes` gives
`list` and leaves the bytes `rest` exactly when `decodeBytes?` gives them, provided the reader
reads `k` bytes as `Array.decodeBytes?` does. -/
theorem readBytes_eq_ok_iff {w : Nat} (hw : 26 ≤ w)
    (hread : ∀ k, ReadsAs bytes (readExact k) (Array.decodeBytes? k)) (s : σ)
    (list rest : List UInt8) :
    (∃ s', readBytes w readExact invalidInput s = (.ok list, s') ∧ bytes s' = rest) ↔
      decodeBytes? (bytes s) = some (list, rest) := by
  have hcount := Count.readT_readsAs (invalidInput := invalidInput) w hread
  unfold readBytes andThen decodeBytes?
  cases ha : CompactSize.decodeBoundedAs? w (bytes s) with
  | none =>
    obtain ⟨e, s₁, hc⟩ := hcount.error s ha
    rw [(CompactSize.decodeBoundedAs?_eq_none_iff hw).mp ha]
    simp [hc]
  | some p =>
    obtain ⟨n, r⟩ := p
    obtain ⟨s₁, hc, hb⟩ := hcount.ok s n r ha
    have hbounded := decodeBounded?_of_decodeBoundedAs? ha
    obtain ⟨⟨mv, hmv⟩, hm, hmn⟩ := hbounded
    simp only at hmn
    subst hmn
    have hloop := readChunks_of_missing hread n.val n.val [] s₁ (by simp)
    rw [hb] at hloop
    simp only [hc, hm]
    by_cases hfit : n.val ≤ r.length
    · obtain ⟨s', h, hb'⟩ := hloop.1 hfit
      simp only [h, hfit, ↓reduceIte, List.nil_append, Prod.mk.injEq, Except.ok.injEq,
        Option.some.injEq]
      constructor
      · rintro ⟨s'', ⟨rfl, rfl⟩, rfl⟩
        exact ⟨rfl, hb'.symm⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨s', ⟨rfl, rfl⟩, hb'⟩
    · obtain ⟨e, s', h⟩ := hloop.2 hfit
      simp [h, hfit]

/-- `readBytes` reads one list of bytes as `decodeBytes?` does, for a `usize` of at least 26
bits and a reader that holds its bytes. So it can be the item reader of `read`: a list of
lists of bytes. -/
theorem readBytes_readsAs {w : Nat} (hw : 26 ≤ w)
    (hread : ∀ k, ReadsAs bytes (readExact k) (Array.decodeBytes? k)) :
    ReadsAs bytes (readBytes w readExact invalidInput) decodeBytes? where
  ok := fun s list rest h => (readBytes_eq_ok_iff hw hread s list rest).mpr h
  error := by
    intro s h
    cases hr : readBytes w readExact invalidInput s with
    | mk y s' =>
      cases y with
      | error e => exact ⟨e, s', rfl⟩
      | ok list =>
        have hok := (readBytes_eq_ok_iff hw hread s list (bytes s')).mp ⟨s', hr, rfl⟩
        rw [h] at hok
        cases hok

/-- `readBytes` from a byte slice, with either library. -/
theorem readBytes_sliceReader_eq_ok_iff {w : Nat} (hw : 26 ≤ w) (io : Io) (unexpectedEof : ε)
    (bs list rest : List UInt8) :
    readBytes w (sliceReader io unexpectedEof) invalidInput bs = (.ok list, rest) ↔
      decodeBytes? bs = some (list, rest) := by
  have := readBytes_eq_ok_iff (invalidInput := invalidInput) hw
    (sliceReader_readsAs io unexpectedEof) bs list rest
  simpa using this

/-- **A failed `read_bytes`.** Either reading the count failed, or the count was read and the
loop failed: `readBytes` returns that error and the state it left. Nothing is assumed about
the reader. -/
theorem readBytes_eq_error {w : Nat} {s s' : σ} {e : ε}
    (h : readBytes w readExact invalidInput s = (.error e, s')) :
    Count.readT readExact invalidInput (CompactSize.Model.tryFromUnsigned w) s = (.error e, s') ∨
      ∃ count s₁,
        Count.readT readExact invalidInput (CompactSize.Model.tryFromUnsigned w) s
          = (.ok count, s₁) ∧
        readChunks readExact count.val [] s₁ = (.error e, s') := by
  unfold readBytes andThen at h
  cases hc : Count.readT readExact invalidInput (CompactSize.Model.tryFromUnsigned w) s with
  | mk y s₁ =>
    rw [hc] at h
    cases y with
    | error e₁ => exact .inl (by simpa using h)
    | ok count => exact .inr ⟨count, s₁, rfl, by simpa using h⟩

/-- The loop asks for at most 4096 bytes at a time: two readers that answer alike every request
of at most 4096 bytes give the same result. -/
private theorem readChunks_congr {r₁ r₂ : ReadExact σ ε}
    (h : ∀ k, k ≤ 4096 → r₁ k = r₂ k) (count : Nat) :
    ∀ (d : Nat) (acc : List UInt8) (s : σ), count - acc.length = d →
      readChunks r₁ count acc s = readChunks r₂ count acc s := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro acc s hd
    rw [readChunks]
    conv => rhs; rw [readChunks]
    by_cases hlt : acc.length < count
    · simp only [hlt, ↓reduceDIte]
      have hk : min (count - acc.length) BYTE_VECTOR_READ_CHUNK_LEN ≤ 4096 :=
        Nat.min_le_right _ _
      rw [h _ hk]
      cases hr : r₂ (min (count - acc.length) BYTE_VECTOR_READ_CHUNK_LEN) s with
      | mk y s₁ =>
        cases y with
        | error e => rfl
        | ok chunk =>
          have hlen : chunk.toList.length =
              min (count - acc.length) BYTE_VECTOR_READ_CHUNK_LEN := by simp
          exact ih (count - (acc ++ chunk.toList).length)
            (by rw [List.length_append, hlen]; simp only [BYTE_VECTOR_READ_CHUNK_LEN]; omega)
            _ _ rfl
    · simp only [hlt, ↓reduceDIte]

/-- **No request above 4096 bytes.** `readBytes` never asks its reader for more than 4096 bytes
at once: two readers that answer alike every request of at most 4096 bytes give the same
result, whatever they do with a larger request. -/
theorem readBytes_congr (w : Nat) {r₁ r₂ : ReadExact σ ε}
    (h : ∀ k, k ≤ 4096 → r₁ k = r₂ k) :
    readBytes w r₁ invalidInput = readBytes w r₂ invalidInput := by
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h4 := h 4 (by decide)
  have h8 := h 8 (by decide)
  funext s
  simp only [readBytes, andThen, Count.readT, Count.read, Count.readUnbounded, h1, h2, h4, h8]
  cases r₂ 1 s with
  | mk y s₁ =>
    cases y with
    | error e => rfl
    | ok flagBytes =>
      simp only
      split <;> rename_i y s₂ hy
      · exact readChunks_congr h _ _ _ _ rfl
      · rfl

/-- **A count with too little behind it costs one request of 4096 bytes**, for a count of at
least 4096, whatever the count: when a request of 4096 bytes fails, the loop returns its error
and the state it left, having asked for nothing else. -/
theorem readChunks_eq_error_of_le {count : Nat} (hcount : 4096 ≤ count) {s s' : σ} {e : ε}
    (h : readExact 4096 s = (.error e, s')) :
    readChunks readExact count [] s = (.error e, s') := by
  have hk : min (count - ([] : List UInt8).length) BYTE_VECTOR_READ_CHUNK_LEN = 4096 := by
    simp only [List.length_nil, BYTE_VECTOR_READ_CHUNK_LEN]; omega
  -- The request made is the one that `h` is about.
  have hok : ∀ k, k = 4096 → ∀ (chunk : Vector UInt8 k) s₁, readExact k s ≠ (.ok chunk, s₁) := by
    rintro k rfl chunk s₁ hc
    rw [h] at hc
    cases hc
  have herr : ∀ k, k = 4096 → ∀ e₁ s₁, readExact k s = (.error e₁, s₁) →
      (Except.error e₁, s₁) = ((.error e, s') : Except ε (List UInt8) × σ) := by
    rintro k rfl e₁ s₁ hc
    rw [h] at hc
    cases hc
    rfl
  rw [readChunks]
  have hlt : ([] : List UInt8).length < count := by simp only [List.length_nil]; omega
  simp only [hlt, ↓reduceDIte]
  split
  · rename_i chunk s₁ hc
    exact absurd hc (hok _ hk chunk s₁)
  · rename_i e₁ s₁ hc
    exact herr _ hk e₁ s₁ hc

end ReadBytes

/-! ## The writers -/

/-- `Vector::write_sized`, `src/lib.rs:252-262`, for a `usize` of `w` bits. The iterator is
given as the length `len` that its `len()` reports and the `items` it yields, kept apart: the
Rust writes the first as the count and then the second, and does not compare them. -/
def writeSized {σ ε α : Type} (writeAll : WriteAll σ ε) (invalidInput : ε) {w : Nat}
    (len : Fin (2^w)) (items : List α) (func : α → Step σ ε Unit) : Step σ ε Unit :=
  andThen (Count.write writeAll invalidInput len) fun _ => Array.Model.tryForEach func items

/-- `Vector::write`, `src/lib.rs:228-233`: `write_sized` on the slice's iterator, whose `len()`
is the number of items. `hlen` holds of every slice: its length is a `usize`. -/
def write {σ ε α : Type} (writeAll : WriteAll σ ε) (invalidInput : ε) {w : Nat}
    (items : List α) (hlen : items.length < 2^w) (func : α → Step σ ε Unit) : Step σ ε Unit :=
  writeSized writeAll invalidInput ⟨items.length, hlen⟩ items func

/-- `Vector::write_nonempty`, `src/lib.rs:237-247`. A `NonEmpty` is a `head` and a `tail`; its
`len()` is `tail.len() + 1` and its iterator yields the head, then the tail
(`nonempty` 0.11.0, `src/lib.rs:333-335`, `:417-422`, `:176-185`). -/
def writeNonempty {σ ε α : Type} (writeAll : WriteAll σ ε) (invalidInput : ε) {w : Nat}
    (head : α) (tail : List α) (hlen : tail.length + 1 < 2^w) (func : α → Step σ ε Unit) :
    Step σ ε Unit :=
  andThen (Count.write writeAll invalidInput ⟨tail.length + 1, hlen⟩) fun _ =>
    Array.Model.tryForEach func (head :: tail)

/-- `Vector::write_bytes`, `src/lib.rs:269-272`: the count, then one `write_all` of the bytes. -/
def writeBytes {σ ε : Type} (writeAll : WriteAll σ ε) (invalidInput : ε) {w : Nat}
    (bytes : List UInt8) (hlen : bytes.length < 2^w) : Step σ ε Unit :=
  andThen (Count.write writeAll invalidInput ⟨bytes.length, hlen⟩) fun _ => writeAll bytes

/-! ## The writers against `encode?` -/

section Writers
variable {σ ε α : Type} {written : σ → List UInt8} {writeAll : WriteAll σ ε} {invalidInput : ε}

/-- `write` passes the slice's length and items to `write_sized`. -/
theorem write_eq_writeSized {w : Nat} (items : List α) (hlen : items.length < 2^w)
    (func : α → Step σ ε Unit) :
    write writeAll invalidInput items hlen func =
      writeSized writeAll invalidInput ⟨items.length, hlen⟩ items func := rfl

/-- `write_nonempty` is `write_sized` with the true length of the head and the tail. -/
theorem writeNonempty_eq_writeSized {w : Nat} (head : α) (tail : List α)
    (hlen : tail.length + 1 < 2^w) (func : α → Step σ ε Unit) :
    writeNonempty writeAll invalidInput head tail hlen func =
      writeSized writeAll invalidInput ⟨(head :: tail).length, hlen⟩ (head :: tail) func := rfl

/-- Calls of `func` that each succeed and append their item's bytes append them all in order. -/
private theorem tryForEach_eq_ok {func : α → Step σ ε Unit} {encodeItem : α → List UInt8}
    (hfunc : ∀ a s, ∃ s', func a s = (.ok (), s') ∧ written s' = written s ++ encodeItem a)
    (items : List α) (s : σ) :
    ∃ s', Array.Model.tryForEach func items s = (.ok (), s') ∧
      written s' = written s ++ items.flatMap encodeItem := by
  induction items generalizing s with
  | nil => exact ⟨s, by simp [Array.Model.tryForEach], by simp⟩
  | cons a as ih =>
    obtain ⟨s₁, hf, hw₁⟩ := hfunc a s
    obtain ⟨s₂, ht, hw₂⟩ := ih s₁
    exact ⟨s₂, by simp [Array.Model.tryForEach, hf, ht], by simp [hw₂, hw₁]⟩

/-- Calls over two lists in turn are the calls over the first, then over the second. -/
private theorem tryForEach_append {β : Type} (f : β → Step σ ε Unit) (xs ys : List β) :
    Array.Model.tryForEach f (xs ++ ys) =
      andThen (Array.Model.tryForEach f xs) fun _ => Array.Model.tryForEach f ys := by
  funext s
  induction xs generalizing s with
  | nil => simp [Array.Model.tryForEach, andThen]
  | cons x xs ih =>
    simp only [List.cons_append, Array.Model.tryForEach, andThen]
    cases hx : f x s with
    | mk y s₁ =>
      cases y with
      | error e => rfl
      | ok u => simpa [andThen] using ih s₁

/-- **What `write_bytes` gives to `write_all`.** For a `usize` of at most 64 bits and a list
within the limit, on every writer `write_bytes` is `write_all` on the count's pieces and then
on the bytes, in turn, stopping at the first failure. Joined, they are what `encodeBytes?`
gives. -/
theorem writeBytes_eq_pieces {w : Nat} (hw : w ≤ 64) (bytes : List UInt8)
    (hlen : bytes.length < 2^w) {enc : List UInt8} (h : encodeBytes? bytes = some enc) :
    ∃ pieces : List (List UInt8), pieces.flatten = enc ∧ pieces.length ≤ 3 ∧
      ∀ {σ ε : Type} (writeAll : WriteAll σ ε) (invalidInput : ε),
        writeBytes writeAll invalidInput bytes hlen = Array.Model.tryForEach writeAll pieces := by
  unfold encodeBytes? at h
  cases hc : CompactSize.encodeBounded? bytes.length with
  | none => simp [hc] at h
  | some count =>
    obtain ⟨pieces, hflat, hl, hp⟩ :=
      Count.write_eq_pieces hw (⟨bytes.length, hlen⟩ : Fin (2^w)) hc
    refine ⟨pieces ++ [bytes], ?_, by simp only [List.length_append, List.length_singleton]; omega,
      fun writeAll invalidInput => ?_⟩
    · simp only [hc, Option.map_some, Option.some.injEq] at h
      simp [hflat, h]
    · rw [tryForEach_append, ← hp writeAll invalidInput]
      funext s
      simp only [writeBytes, andThen, Array.Model.tryForEach]
      cases Count.write writeAll invalidInput (⟨bytes.length, hlen⟩ : Fin (2^w)) s with
      | mk y s₁ =>
        cases y with
        | error e => rfl
        | ok u =>
          cases hb : writeAll bytes s₁ with
          | mk z s₂ => cases z <;> simp [hb]

/-- **What `write_sized` gives to `write_all`**, for an item function that only writes: one that
is `write_all` on the pieces `itemPieces` of its item, in turn. For a `usize` of at most 64 bits
and a reported length within the limit, `write_sized` is `write_all` on the count's pieces and
then on every item's pieces, in turn, stopping at the first failure, whatever the writer. -/
theorem writeSized_eq_pieces {w : Nat} (hw : w ≤ 64) (len : Fin (2^w)) {count : List UInt8}
    (h : CompactSize.encodeBounded? len.val = some count) (itemPieces : α → List (List UInt8))
    {func : α → Step σ ε Unit}
    (hfunc : ∀ a, func a = Array.Model.tryForEach writeAll (itemPieces a)) (items : List α) :
    ∃ pieces : List (List UInt8), pieces.flatten = count ∧ pieces.length ≤ 2 ∧
      writeSized writeAll invalidInput len items func =
        Array.Model.tryForEach writeAll (pieces ++ items.flatMap itemPieces) := by
  obtain ⟨pieces, hflat, hl, hp⟩ := Count.write_eq_pieces hw len h
  refine ⟨pieces, hflat, hl, ?_⟩
  have hitems : Array.Model.tryForEach func items =
      Array.Model.tryForEach writeAll (items.flatMap itemPieces) := by
    induction items with
    | nil => rfl
    | cons a as ih =>
      rw [List.flatMap_cons, tryForEach_append, ← ih, ← hfunc a]
      funext s
      simp only [Array.Model.tryForEach, andThen]
      cases func a s with
      | mk y s₁ => cases y <;> rfl
  rw [tryForEach_append, ← hp writeAll invalidInput, ← hitems]
  rfl

/-- **What `write_sized` writes.** For a `usize` of at most 64 bits, a writer that appends, and
a `func` that succeeds and appends `encodeItem` of its item: a reported length within
`MAX_COMPACT_SIZE` is written as the count, followed by every item yielded, whether or not the
two agree. A reported length above the limit is refused (`writeSized_of_gt`). -/
theorem writeSized_eq {w : Nat} (hw : w ≤ 64) (happ : Appends written writeAll)
    {func : α → Step σ ε Unit} {encodeItem : α → List UInt8}
    (hfunc : ∀ a s, ∃ s', func a s = (.ok (), s') ∧ written s' = written s ++ encodeItem a)
    (len : Fin (2^w)) (items : List α) (s : σ) :
    match CompactSize.encodeBounded? len.val with
    | some count => ∃ s', writeSized writeAll invalidInput len items func s = (.ok (), s') ∧
        written s' = written s ++ count ++ items.flatMap encodeItem
    | none => writeSized writeAll invalidInput len items func s = (.error invalidInput, s) := by
  have hc := Count.write_eq (invalidInput := invalidInput) hw happ len s
  cases he : CompactSize.encodeBounded? len.val with
  | none =>
    rw [he] at hc
    simp [writeSized, andThen, hc]
  | some count =>
    rw [he] at hc
    obtain ⟨s₁, hc, hw₁⟩ := hc
    obtain ⟨s₂, ht, hw₂⟩ := tryForEach_eq_ok hfunc items s₁
    exact ⟨s₂, by simp [writeSized, andThen, hc, ht], by rw [hw₂, hw₁]⟩

/-- **`write` is `encode?`**, under the conditions of `writeSized_eq`: it appends what
`encode?` gives for the items, and refuses with `invalidInput`, nothing written, exactly the
lists `encode?` refuses. So does `write_sized` when the reported length is the number of items,
and `write_nonempty`. -/
theorem write_eq_encode? {w : Nat} (hw : w ≤ 64) (happ : Appends written writeAll)
    {func : α → Step σ ε Unit} {encodeItem : α → List UInt8}
    (hfunc : ∀ a s, ∃ s', func a s = (.ok (), s') ∧ written s' = written s ++ encodeItem a)
    (items : List α) (hlen : items.length < 2^w) (s : σ) :
    match encode? (fun item => some (encodeItem item)) items with
    | some enc => ∃ s', write writeAll invalidInput items hlen func s = (.ok (), s') ∧
        written s' = written s ++ enc
    | none => write writeAll invalidInput items hlen func s = (.error invalidInput, s) := by
  have h := writeSized_eq (invalidInput := invalidInput) hw happ hfunc ⟨items.length, hlen⟩
    items s
  rw [encode?_eq_map_flatMap, write_eq_writeSized]
  cases he : CompactSize.encodeBounded? items.length with
  | none => simpa [he] using h
  | some count => simpa [he, List.append_assoc] using h

/-- **A reported length that is not the number of items does not write those items' list.**
What `write_sized` writes for a reported length `len` within the limit, the count and then the
items, is what `encode?` gives for the items exactly when `len` is the number of items. The
bytes may still be another list's: a length of 2 before one item of two bytes is the encoding
of two items of one byte. -/
theorem count_append_eq_encode?_iff (encodeItem : α → List UInt8) (len : Nat) (items : List α)
    (hle : len ≤ CompactSize.MAX_COMPACT_SIZE) :
    (CompactSize.encodeBounded? len).map (· ++ items.flatMap encodeItem) =
        encode? (fun item => some (encodeItem item)) items ↔ len = items.length := by
  constructor
  · intro h
    rw [encode?_eq_map_flatMap] at h
    have hlt : len < 2^64 := by simp only [CompactSize.MAX_COMPACT_SIZE] at hle; omega
    by_cases hn : items.length ≤ CompactSize.MAX_COMPACT_SIZE
    · have hnlt : items.length < 2^64 := by
        simp only [CompactSize.MAX_COMPACT_SIZE] at hn; omega
      simp only [CompactSize.encodeBounded?, hle, hn, ↓reduceDIte, Option.map_some,
        Option.some.injEq, List.append_cancel_right_eq] at h
      -- The two counts have the same bytes, so they are read back as the same number.
      have h₁ := CompactSize.decode?_encode_append ⟨len, hlt⟩ []
      have h₂ := CompactSize.decode?_encode_append ⟨items.length, hnlt⟩ []
      rw [h, h₂] at h₁
      simpa using congrArg (fun p => p.map fun q => q.1.val) h₁.symm
    · simp [CompactSize.encodeBounded?, hle, hn] at h
  · rintro rfl
    rw [encode?_eq_map_flatMap]

/-- **A length above the limit is refused before anything is written**, for a `usize` of at
most 64 bits, any writer and any `func`: `write_sized` fails with `invalidInput`, the writer's
state is as it was, and `func` is not called. -/
theorem writeSized_of_gt {w : Nat} (hw : w ≤ 64) (len : Fin (2^w))
    (hgt : CompactSize.MAX_COMPACT_SIZE < len.val) (items : List α) (func : α → Step σ ε Unit)
    (s : σ) : writeSized writeAll invalidInput len items func s = (.error invalidInput, s) := by
  simp [writeSized, andThen, Count.write_of_gt writeAll invalidInput hw len hgt s]

/-- **A list of bytes above the limit is refused before anything is written**, for a `usize` of
at most 64 bits and any writer. -/
theorem writeBytes_of_gt {w : Nat} (hw : w ≤ 64) (bytes : List UInt8)
    (hlen : bytes.length < 2^w) (hgt : CompactSize.MAX_COMPACT_SIZE < bytes.length) (s : σ) :
    writeBytes writeAll invalidInput bytes hlen s = (.error invalidInput, s) := by
  simp [writeBytes, andThen, Count.write_of_gt writeAll invalidInput hw ⟨bytes.length, hlen⟩ hgt s]

/-- **A failed `write_sized`.** Either writing the count failed, or the count was written and
a call of `func` failed: `write_sized` returns that error and the state it left, with the count
and the earlier items already given to the writer. Nothing is assumed about the writer or
`func`. `Array.Model.write_eq_error` says which item it was. -/
theorem writeSized_eq_error {w : Nat} {len : Fin (2^w)} {items : List α}
    {func : α → Step σ ε Unit} {s s' : σ} {e : ε}
    (h : writeSized writeAll invalidInput len items func s = (.error e, s')) :
    Count.write writeAll invalidInput len s = (.error e, s') ∨
      ∃ s₁, Count.write writeAll invalidInput len s = (.ok (), s₁) ∧
        Array.Model.write items func s₁ = (.error e, s') := by
  unfold writeSized andThen at h
  cases hc : Count.write writeAll invalidInput len s with
  | mk y s₁ =>
    rw [hc] at h
    cases y with
    | error e₁ => exact .inl (by simpa using h)
    | ok u => exact .inr ⟨s₁, rfl, by simpa [Array.Model.write] using h⟩

/-- **`write_bytes` is `encodeBytes?`**, for a `usize` of at most 64 bits and a writer that
appends: it appends what `encodeBytes?` gives, and refuses with `invalidInput`, nothing
written, exactly the lists `encodeBytes?` refuses. -/
theorem writeBytes_eq_encodeBytes? {w : Nat} (hw : w ≤ 64) (happ : Appends written writeAll)
    (bytes : List UInt8) (hlen : bytes.length < 2^w) (s : σ) :
    match encodeBytes? bytes with
    | some enc => ∃ s', writeBytes writeAll invalidInput bytes hlen s = (.ok (), s') ∧
        written s' = written s ++ enc
    | none => writeBytes writeAll invalidInput bytes hlen s = (.error invalidInput, s) := by
  have hc := Count.write_eq (invalidInput := invalidInput) hw happ ⟨bytes.length, hlen⟩ s
  unfold encodeBytes?
  cases he : CompactSize.encodeBounded? bytes.length with
  | none =>
    simp only [he] at hc
    simp [writeBytes, andThen, hc]
  | some count =>
    simp only [he] at hc
    obtain ⟨s₁, hc, hw₁⟩ := hc
    obtain ⟨s₂, hb, hw₂⟩ := happ bytes s₁
    exact ⟨s₂, by simp [writeBytes, andThen, hc, hb], by rw [hw₂, hw₁, List.append_assoc]⟩

/-- **A failed `write_bytes`.** Either writing the count failed, or the count was written and
the one `write_all` of the bytes failed. Nothing is assumed about the writer. -/
theorem writeBytes_eq_error {w : Nat} {bytes : List UInt8} {hlen : bytes.length < 2^w}
    {s s' : σ} {e : ε} (h : writeBytes writeAll invalidInput bytes hlen s = (.error e, s')) :
    Count.write writeAll invalidInput (⟨bytes.length, hlen⟩ : Fin (2^w)) s = (.error e, s') ∨
      ∃ s₁, Count.write writeAll invalidInput (⟨bytes.length, hlen⟩ : Fin (2^w)) s
          = (.ok (), s₁) ∧ writeAll bytes s₁ = (.error e, s') := by
  unfold writeBytes andThen at h
  cases hc : Count.write writeAll invalidInput (⟨bytes.length, hlen⟩ : Fin (2^w)) s with
  | mk y s₁ =>
    rw [hc] at h
    cases y with
    | error e₁ => exact .inl (by simpa using h)
    | ok u => exact .inr ⟨s₁, rfl, by simpa using h⟩

end Writers

/-! ## The size functions -/

/-- `CompactSize::serialized_size`, `src/lib.rs:157-164`, for a `usize` of `w` bits. It has no
limit: it gives a size for a count that `CompactSize::write` refuses. -/
def Count.serializedSize {w : Nat} (size : Fin (2^w)) : Nat :=
  if size.val < 253 then 1
  else if size.val ≤ 0xFFFF then 3
  else if size.val ≤ 0xFFFFFFFF then 5
  else 9

/-- `Vector::serialized_size_of_u8_vec`, `src/lib.rs:275-278`. The Rust adds in `usize`; the sum
here is a natural number, and is the Rust's only when it is below `2^w`. -/
def serializedSizeOfU8Vec {w : Nat} (bytes : List UInt8) (hlen : bytes.length < 2^w) : Nat :=
  Count.serializedSize (⟨bytes.length, hlen⟩ : Fin (2^w)) + bytes.length

/-- **`serialized_size` is the length of `encode`**, for a `usize` of at most 64 bits, on every
count, within the limit or above it. -/
theorem Count.serializedSize_eq_length_encode {w : Nat} (hw : w ≤ 64) (size : Fin (2^w)) :
    Count.serializedSize size = (CompactSize.encode ⟨size.val,
      Nat.lt_of_lt_of_le size.isLt (Nat.pow_le_pow_right (by decide) hw)⟩).length := by
  unfold Count.serializedSize CompactSize.encode
  by_cases h₁ : size.val < 253
  · have : size.val ≤ 252 := by omega
    simp [h₁, this]
  · have n₁ : ¬ size.val ≤ 252 := by omega
    by_cases h₂ : size.val ≤ 0xFFFF
    · simp [h₁, n₁, h₂]
    · by_cases h₃ : size.val ≤ 0xFFFFFFFF
      · simp [h₁, n₁, h₂, h₃]
      · simp [h₁, n₁, h₂, h₃]

/-- **`serialized_size_of_u8_vec` is the length of what `encodeBytes?` gives**, for a `usize` of
26 to 64 bits and a list that `encodeBytes?` accepts, and the sum fits the `usize`, so it is
the Rust's. `write_bytes` writes those bytes on a writer that appends
(`writeBytes_eq_encodeBytes?`). For a list above the limit the size is still a number, and
nothing is written. -/
theorem serializedSizeOfU8Vec_eq_length {w : Nat} (hw26 : 26 ≤ w) (hw : w ≤ 64)
    {bytes enc : List UInt8} (hlen : bytes.length < 2^w) (h : encodeBytes? bytes = some enc) :
    serializedSizeOfU8Vec bytes hlen = enc.length ∧ serializedSizeOfU8Vec bytes hlen < 2^w := by
  obtain ⟨hle, hl⟩ := length_of_encodeBytes?_eq_some h
  refine ⟨by rw [hl, serializedSizeOfU8Vec, Count.serializedSize_eq_length_encode hw], ?_⟩
  have hpow : 2^26 ≤ 2^w := Nat.pow_le_pow_right (by decide) hw26
  have hsize : Count.serializedSize (⟨bytes.length, hlen⟩ : Fin (2^w)) ≤ 9 := by
    unfold Count.serializedSize
    split
    · decide
    · split
      · decide
      · split <;> decide
  simp only [CompactSize.MAX_COMPACT_SIZE] at hle
  simp only [serializedSizeOfU8Vec]
  omega

/-! ## Examples -/

/-- A fixed block `&mut [u8]` as the writer: the bytes written and the room left. When the
bytes do not fit, `write_all` fails with `writeZero`; `corez` 0.1.1 then has written nothing
of them (`src/io/impls.rs:108-116`), and the standard library what fits
(`impl Write for &mut [u8]`). -/
def blockWriter {ε : Type} (io : Io) (writeZero : ε) : WriteAll (List UInt8 × Nat) ε :=
  fun buf (written, room) =>
    if buf.length ≤ room then (.ok (), (written ++ buf, room - buf.length))
    else (.error writeZero, match io with
      | .corez => (written, room)
      | .std => (written ++ buf.take room, 0))

section Examples

/-- The kinds of `io::Error` in the examples. -/
private inductive Kind where
  | unexpectedEof
  | invalidInput
  | writeZero

/-- An item of one byte, read from a slice. -/
private def byteItem (io : Io) : Step (List UInt8) Kind (Vector UInt8 1) :=
  sliceReader io .unexpectedEof 1

/-- An item of one byte, written with one `write_all`. -/
private def writeByte {σ : Type} (writeAll : WriteAll σ Kind) (b : UInt8) : Step σ Kind Unit :=
  writeAll [b]

-- A list of two items, with a byte left.
example (io : Io) : read 64 (sliceReader io .unexpectedEof) .invalidInput (byteItem io)
    [2, 7, 8, 9] = (.ok [#v[7], #v[8]], [9]) := by cases io <;> (rw [read_eq_countDown]; rfl)

-- A count cut short: the two libraries leave different bytes.
example : read 64 (sliceReader .corez .unexpectedEof) .invalidInput (byteItem .corez)
    [253, 1] = (.error .unexpectedEof, [1]) := by rw [read_eq_countDown]; rfl
example : read 64 (sliceReader .std .unexpectedEof) .invalidInput (byteItem .std)
    [253, 1] = (.error .unexpectedEof, []) := by rw [read_eq_countDown]; rfl

-- A count read and then refused leaves the bytes after it, with either library.
example (io : Io) : read 64 (sliceReader io .unexpectedEof) .invalidInput (byteItem io)
    [253, 5, 0, 9, 9] = (.error .invalidInput, [9, 9]) := by
  cases io <;> (rw [read_eq_countDown]; rfl)
example (io : Io) : read 64 (sliceReader io .unexpectedEof) .invalidInput (byteItem io)
    [254, 1, 0, 0, 2, 9, 9] = (.error .invalidInput, [9, 9]) := by
  cases io <;> (rw [read_eq_countDown]; rfl)

-- A count of 2^32 in nine bytes is refused, and the bytes after it are left.
example (io : Io) : read 64 (sliceReader io .unexpectedEof) .invalidInput (byteItem io)
    [255, 0, 0, 0, 0, 1, 0, 0, 0, 9, 9] = (.error .invalidInput, [9, 9]) := by
  cases io <;> (rw [read_eq_countDown]; rfl)

-- A count of three with two items after it: the third call fails.
example : read 64 (sliceReader .corez .unexpectedEof) .invalidInput (byteItem .corez)
    [3, 7, 8] = (.error .unexpectedEof, []) := by rw [read_eq_countDown]; rfl

-- A list of bytes, with a byte left: the loop makes one request of two bytes.
example (io : Io) : readBytes 64 (sliceReader io Kind.unexpectedEof) Kind.invalidInput
    [2, 7, 8, 9] = (.ok [7, 8], [9]) := by
  have h : Count.readT (sliceReader io Kind.unexpectedEof) Kind.invalidInput
      (CompactSize.Model.tryFromUnsigned 64) [2, 7, 8, 9] = (.ok 2, [7, 8, 9]) := by
    cases io <;> rfl
  have h₁ : readChunks (sliceReader io Kind.unexpectedEof) 2 [] [7, 8, 9] =
      readChunks (sliceReader io Kind.unexpectedEof) 2 [7, 8] [9] := by
    rw [readChunks]
    cases io <;> rfl
  have h₂ : readChunks (sliceReader io Kind.unexpectedEof) 2 [7, 8] [9] = (.ok [7, 8], [9]) := by
    rw [readChunks]
    rfl
  simp only [readBytes, andThen, h]
  exact h₁.trans h₂

-- A count of three with two bytes after it: the request for three fails, and the two
-- libraries leave different bytes.
example : readBytes 64 (sliceReader .corez Kind.unexpectedEof) Kind.invalidInput
    [3, 7, 8] = (.error .unexpectedEof, [7, 8]) := by
  have h : Count.readT (sliceReader .corez Kind.unexpectedEof) Kind.invalidInput
      (CompactSize.Model.tryFromUnsigned 64) [3, 7, 8] = (.ok 3, [7, 8]) := rfl
  simp only [readBytes, andThen, h]
  rw [readChunks]
  rfl
example : readBytes 64 (sliceReader .std Kind.unexpectedEof) Kind.invalidInput
    [3, 7, 8] = (.error .unexpectedEof, []) := by
  have h : Count.readT (sliceReader .std Kind.unexpectedEof) Kind.invalidInput
      (CompactSize.Model.tryFromUnsigned 64) [3, 7, 8] = (.ok 3, [7, 8]) := rfl
  simp only [readBytes, andThen, h]
  rw [readChunks]
  rfl

-- A reported length of 3 with two items: the count says 3, and the write succeeds.
example : writeSized (w := 64) vecWriter Kind.invalidInput 3 [1, 2] (writeByte vecWriter)
    [] = (.ok (), [3, 1, 2]) := rfl

-- A length above the limit is refused, with nothing written.
example : writeSized (w := 64) vecWriter Kind.invalidInput 0x02000001 [1, 2]
    (writeByte vecWriter) [9] = (.error .invalidInput, [9]) := rfl

-- A block with room for the count and two of three items: a count of 3, then two items.
example (io : Io) : write (w := 64) (blockWriter io .writeZero) Kind.invalidInput
    [1, 2, 3] (by decide) (writeByte (blockWriter io .writeZero)) ([], 3)
      = (.error .writeZero, ([3, 1, 2], 0)) := by cases io <;> rfl

-- A count of 253 into a block with room for 2: half a count, and which half is the library's.
example : Count.write (w := 64) (blockWriter .corez Kind.writeZero) .invalidInput 253
    ([], 2) = (.error .writeZero, ([253], 1)) := rfl
example : Count.write (w := 64) (blockWriter .std Kind.writeZero) .invalidInput 253
    ([], 2) = (.error .writeZero, ([253, 253], 0)) := rfl

-- The size of each count row.
example : Count.serializedSize (w := 64) 252 = 1 := by decide
example : Count.serializedSize (w := 64) 253 = 3 := by decide
example : Count.serializedSize (w := 64) 0x10000 = 5 := by decide
example : Count.serializedSize (w := 64) 0x100000000 = 9 := by decide

-- A size is given for a count that the writer refuses.
example : Count.serializedSize (w := 64) 0x02000001 = 5 ∧
    CompactSize.encodeBounded? 0x02000001 = none := by decide

-- On a 32-bit target the largest count has a size of 5.
example : Count.serializedSize (w := 32) 0xFFFFFFFF = 5 := by decide

end Examples

end Zcash.Encoding.Vector.Model
