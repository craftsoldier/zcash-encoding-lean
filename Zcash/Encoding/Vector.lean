import Zcash.Encoding.CompactSize
import Zcash.Encoding.Array

/-!
# `Vector`: a list with its count in front

`zcash_encoding`'s `Vector` writes a list as a CompactSize count and then the items. The
protocol specification has no general type for it: §7.1 lists each count beside its sequence,
such as `nSpendsSapling` before `vSpendsSapling`.

The word has two meanings here. `Vector α n` is Lean's type of exactly `n` items, which the
`Array` statements read and write. The subject of the file is the crate's `Vector`, a list of
any length.

The count is in the bytes, so the reader gives a list and no count: the count is how the
length is written down, and not a part of the list. A count in the bytes is a claim by whoever
writes them, and four things are needed of the format. "What is proved" is grouped under them.

What is proved:

- Agreement on the list and where it ends.
  - Reading inverts writing. What `encode?` writes for `items`, followed by `rest`, is read as
    `items` and `rest`, when what is written for each item of `items` is read back as the item.
  - A list is read only from what `encode?` writes for it, when an item is read only from its
    own encoding. Together: a list is read exactly from what `encode?` writes for it, when an
    item is read exactly from its own encoding. The condition on an item is the conclusion
    for a list, so a list may be an item.
  - Bytes added after the input change neither the list read nor where the reading stops, when
    the same holds for one item. No item writer is needed.
- One spelling.
  - Two inputs that are read as the same list, with the same bytes left, are the same bytes,
    when the same holds for one item. No item writer is needed.
  - An item that is read exactly from its own encoding has one spelling and the same end. So
    that one fact about an item gives one spelling and the same end for the list.
- Work bounded by the bytes given.
  - A list that is read took at least `k` bytes for each item and one for the count, for items
    of at least `k` bytes. So the list has fewer items than bytes were given, for items of at
    least one byte.
  - A count that needs more bytes than follow it is refused, with or without the limit. So such
    a count can be refused before any item is read, and for items of at least one byte the
    limit is not what bounds the items read.
  - The limit on the count only refuses, and refuses exactly the lists above it: the reader
    with the limit gives a list exactly when the reader without it gives that list and the
    list is within the limit.
  - The limit decides nothing on fewer than `5 + 0x02000001 * k` bytes, for items of at least
    `k` bytes: at most `0x02000005` bytes for items of one byte. The bound is exact for items
    of exactly `k` bytes.
  - The limit of an item that is itself a list decides nothing either: two item readers that
    agree on fewer than `m` bytes give the same list from fewer than `m` bytes.
- An honest count.
  - `encode?` agrees with `Written`, a description that shares nothing with its definition:
    the encoding built one item at a time from the empty list. For an item writer that never
    refuses, `encode?` gives the count and then the encoding of each item.
  - The writer refuses only when it must: a list has no encoding exactly when it is above the
    limit or holds an item with no encoding.
  - The count written is read back as the number of items, with the encodings of those items
    after it.
  - A list that is read has as many items as its count says.
- Lists of bytes.
  - A list of bytes is a list of items of one byte, for the writer and for the reader. A list
    of bytes is written as its count's bytes and one byte for each, and is read exactly from
    what is written for it.
  - A list of bytes may be an item of a list: one spelling, the same end whatever follows, and
    at least one byte. A list of lists of bytes is read exactly from what is written for it,
    with nothing assumed.

What is not stated:

- Anything about the code of `zcash_encoding`. The file holds statements of the intent only.
- The work a reader does. The readers here are functions, with no cost.
- The bytes a writer has given before a refusal. `encode?` gives an encoding or `none`.
- Agreement on the list itself. `decode?` is a function, so the same bytes give the same list
  and the same bytes left, and no theorem can add to that.
- A bound on the items read for items of no bytes. Only the limit bounds them then.

What is taken as given:

- An item reader and an item writer, from whoever uses the file. The item writer may refuse.
  Each theorem names what it asks of them.
- The limit `MAX_COMPACT_SIZE`, which is `0x02000000`. The specification does not state it.
- The statements for the count, in `CompactSize.lean`, and for `n` items, in `Array.lean`.
-/

namespace Zcash.Encoding.Vector

/-- Writes the count of `items`, then the encoding of each item in order. `none` for a list
longer than `MAX_COMPACT_SIZE`, and `none` if `encodeItem?` gives `none` for any item.

The item writer can refuse because an item may have no encoding, such as a list longer than
the limit. The item writer of `zcash_encoding` 0.5.1 can fail too, and the list writer fails
with it (`Vector::write`, `lib.rs:228-233`, through `Vector::write_sized`, `lib.rs:252-262`).

Protocol Spec §7.1 gives each sequence a count before it, such as `nSpendsSapling` before
`vSpendsSapling`. The limit is not stated in the specification: `zcash_encoding` 0.5.1 refuses
a larger count (`CompactSize::write`, `lib.rs:123-131`). -/
def encode? {α : Type} (encodeItem? : α → Option (List UInt8)) (items : List α) :
    Option (List UInt8) :=
  match CompactSize.encodeBounded? items.length, items.mapM encodeItem? with
  | some count, some encodings => some (count ++ encodings.flatten)
  | _, _ => none

/-- Reads a count, then that many items, and gives them with the remaining bytes. `none` if the
count is cut short, is not in its shortest form or is above `MAX_COMPACT_SIZE`, or if an item
cannot be read.

Not stated in the specification: derived as the inverse of the writer. -/
def decode? {α : Type} (decodeItem? : List UInt8 → Option (α × List UInt8)) (bs : List UInt8) :
    Option (List α × List UInt8) :=
  match CompactSize.decodeBounded? bs with
  | none => none
  | some (n, rest) =>
    match Array.decode? decodeItem? n.val rest with
    | none => none
    | some (items, rest') => some (items.toList, rest')

-- Two items of one byte: the count 2, then the items.
example : encode? (fun b : UInt8 => some [b]) [7, 8] = some [2, 7, 8] := by decide
-- No items: the count 0 alone.
example : encode? (fun b : UInt8 => some [b]) [] = some [0] := by decide
-- The item writer refuses the byte `0xFF`, so the list is refused. No count is given.
example : encode? (fun b : UInt8 => if b = 0xFF then none else some [b]) [7, 0xFF] = none := by
  decide
-- The byte after the two items is left over.
example : decode? (Array.decodeBytes? 1) [2, 7, 8, 9] = some ([#v[7], #v[8]], [9]) := by decide
-- A count of 0 reads no items and leaves the rest.
example : decode? (Array.decodeBytes? 1) [0, 7] = some ([], [7]) := by decide
-- The count says 3 and only two items follow. Nothing is returned, not the first two.
example : decode? (Array.decodeBytes? 1) [3, 7, 8] = none := by decide
-- The count 2 written in three bytes is not its shortest form.
example : decode? (Array.decodeBytes? 1) [0xFD, 2, 0, 7, 8] = none := by decide
-- The count is cut short: `0xFD` announces two more bytes of count and one follows.
example : decode? (Array.decodeBytes? 1) [0xFD, 2] = none := by decide
-- The count says 1 where two items were written. One is read and the other is left whole. The
-- reader cannot tell that the count is wrong.
example : decode? (Array.decodeBytes? 1) [1, 7, 8] = some ([#v[7]], [8]) := by decide

/-! ## What the writer is

`encode?` is defined through `mapM` and a list of encodings. `Written` describes the same
encoding with neither, one item at a time, and the two agree. The writer refuses a list above
the limit and a list that holds an item with no encoding, and no other list. -/

/-- `mapM` gives `l'` exactly when `f` gives a value for every item of `l`, and `l'` holds those
values in order. -/
private theorem mapM_eq_some_iff {α β : Type} {f : α → Option β} {l : List α} {l' : List β} :
    l.mapM f = some l' ↔ l.map f = l'.map some := by
  induction l generalizing l' with
  | nil => cases l' <;> simp
  | cons a tail ih =>
    cases l' with
    | nil => simp [Option.bind_eq_some_iff]
    | cons b tail' => simp [Option.bind_eq_some_iff, ih]

/-- The definition of the writer with `mapM` unfolded. A list has an encoding exactly when it
has at most `MAX_COMPACT_SIZE` items and each item has an encoding. The encoding is the count,
then the encodings of the items in order: `encodings` holds one for each item, in the order of
`items`, and each is what `encodeItem?` gives for its item. -/
private theorem encode?_eq_some_iff {α : Type} {encodeItem? : α → Option (List UInt8)}
    {items : List α} {enc : List UInt8} :
    encode? encodeItem? items = some enc ↔
      ∃ h : items.length ≤ CompactSize.MAX_COMPACT_SIZE, ∃ encodings : List (List UInt8),
        items.map encodeItem? = encodings.map some ∧
        enc = CompactSize.encode
            ⟨items.length, by simp only [CompactSize.MAX_COMPACT_SIZE] at h; omega⟩ ++
          encodings.flatten := by
  unfold encode? CompactSize.encodeBounded?
  by_cases h : items.length ≤ CompactSize.MAX_COMPACT_SIZE
  · simp only [h, ↓reduceDIte, exists_true_left, ← mapM_eq_some_iff]
    cases items.mapM encodeItem? <;> simp [eq_comm]
  · simp [h]

/-- What is written for a list, one item at a time, with no `mapM` and no list of encodings.
The empty list is written as the count 0. One more item at the front replaces the count of
`tail` by the count of one more, and puts the encoding of the item between the count and the
encodings of `tail`. No rule gives an encoding to a list above the limit or to a list that
holds an item with no encoding.

Not stated in the specification. A description of the writer that shares nothing with the
shape of `encode?`, to check that definition against. -/
inductive Written {α : Type} (encodeItem? : α → Option (List UInt8)) :
    List α → List UInt8 → Prop
  | nil : Written encodeItem? [] [0]
  | cons {item : α} {tail : List α} {enc count count' body : List UInt8} :
      encodeItem? item = some enc → Written encodeItem? tail (count ++ body) →
      CompactSize.encodeBounded? tail.length = some count →
      CompactSize.encodeBounded? (tail.length + 1) = some count' →
      Written encodeItem? (item :: tail) (count' ++ enc ++ body)

/-- A count within the limit is written as `CompactSize.encode` writes it, and no other count
is written. -/
private theorem encodeBounded?_eq_some_iff {n : Nat} {count : List UInt8} :
    CompactSize.encodeBounded? n = some count ↔
      ∃ h : n ≤ CompactSize.MAX_COMPACT_SIZE, count =
        CompactSize.encode ⟨n, by simp only [CompactSize.MAX_COMPACT_SIZE] at h; omega⟩ := by
  unfold CompactSize.encodeBounded?
  by_cases h : n ≤ CompactSize.MAX_COMPACT_SIZE
  · simp [h, eq_comm]
  · simp [h]

/-- `encode?` writes `enc` for `items` exactly when `enc` is built for `items` by the two rules
of `Written`. So the definition of the writer and the description one item at a time agree on
every list, every item writer and every refusal. -/
theorem encode?_eq_some_iff_written {α : Type} {encodeItem? : α → Option (List UInt8)}
    {items : List α} {enc : List UInt8} :
    encode? encodeItem? items = some enc ↔ Written encodeItem? items enc := by
  constructor
  · intro h
    induction items generalizing enc with
    | nil =>
      obtain rfl : CompactSize.encode 0 = enc := by
        simpa [encode?, CompactSize.encodeBounded?] using h
      exact Written.nil
    | cons item tail ih =>
      obtain ⟨hle, encodings, hall, rfl⟩ := encode?_eq_some_iff.mp h
      cases encodings with
      | nil => simp at hall
      | cons first encodings =>
        simp only [List.map_cons, List.cons.injEq] at hall
        have htail : tail.length ≤ CompactSize.MAX_COMPACT_SIZE :=
          Nat.le_of_succ_le (by simpa using hle)
        have hwritten := ih (encode?_eq_some_iff.mpr ⟨htail, encodings, hall.2, rfl⟩)
        have hbuilt := Written.cons hall.1 hwritten
          (encodeBounded?_eq_some_iff.mpr ⟨htail, rfl⟩)
          (encodeBounded?_eq_some_iff.mpr ⟨by simpa using hle, rfl⟩)
        rw [List.append_assoc] at hbuilt
        exact hbuilt
  · intro h
    induction h with
    | nil =>
      have hzero : ([0] : List UInt8) = CompactSize.encode 0 ++ [] := by decide
      exact encode?_eq_some_iff.mpr ⟨Nat.zero_le _, [], rfl, hzero⟩
    | @cons item tail first count count' body hfirst _ hcount hcount' ih =>
      obtain ⟨htail, encodings, hall, hsplit⟩ := encode?_eq_some_iff.mp ih
      obtain ⟨_, rfl⟩ := encodeBounded?_eq_some_iff.mp hcount
      obtain ⟨hle, rfl⟩ := encodeBounded?_eq_some_iff.mp hcount'
      obtain rfl := List.append_cancel_left hsplit
      refine encode?_eq_some_iff.mpr ⟨hle, first :: encodings, ?_, ?_⟩
      · rw [List.map_cons, List.map_cons, hfirst, hall]
      · rw [List.flatten_cons, List.append_assoc]
        rfl

/-- For an item writer that never refuses, the writer gives the count of `items`, then the
encoding of each item in order. Only a list above the limit is refused. -/
theorem encode?_eq_map_flatMap {α : Type} (encodeItem : α → List UInt8) (items : List α) :
    encode? (fun item => some (encodeItem item)) items =
      (CompactSize.encodeBounded? items.length).map (· ++ items.flatMap encodeItem) := by
  have hall : items.mapM (fun item => some (encodeItem item)) = some (items.map encodeItem) :=
    mapM_eq_some_iff.mpr (by simp)
  unfold encode?
  rw [hall, List.flatMap_def]
  cases CompactSize.encodeBounded? items.length <;> rfl

/-- `mapM` gives `none` exactly when `f` gives `none` for some item of `l`. -/
private theorem mapM_eq_none_iff {α β : Type} {f : α → Option β} {l : List α} :
    l.mapM f = none ↔ ∃ a ∈ l, f a = none := by
  induction l with
  | nil => simp
  | cons a tail ih =>
    cases h : f a with
    | none => simp [h]
    | some b =>
      have htail : (∃ x ∈ a :: tail, f x = none) ↔ ∃ x ∈ tail, f x = none := by simp [h]
      rw [htail, ← ih]
      cases hrest : tail.mapM f <;> simp [h, hrest]

/-- The writer refuses only when it must: a list has no encoding exactly when it has more than
`MAX_COMPACT_SIZE` items or holds an item with no encoding. So the list writer refuses what its
item writer refuses, and refuses nothing else within the limit. -/
theorem encode?_eq_none_iff {α : Type} {encodeItem? : α → Option (List UInt8)}
    {items : List α} :
    encode? encodeItem? items = none ↔
      CompactSize.MAX_COMPACT_SIZE < items.length ∨ ∃ item ∈ items, encodeItem? item = none := by
  rw [← mapM_eq_none_iff]
  unfold encode? CompactSize.encodeBounded?
  by_cases h : items.length ≤ CompactSize.MAX_COMPACT_SIZE
  · simp only [h, ↓reduceDIte, Nat.not_lt.mpr h, false_or]
    cases items.mapM encodeItem? <;> simp
  · simp [h, Nat.lt_of_not_le h]

/-! ## Reading inverts writing -/

/-- `decode?` gives `items` and `rest` exactly when a count is read at the front, and then that
many items, which are `items`, with `rest` left. -/
private theorem decode?_eq_some_iff_exists {α : Type}
    {decodeItem? : List UInt8 → Option (α × List UInt8)} {bs rest : List UInt8}
    {items : List α} :
    decode? decodeItem? bs = some (items, rest) ↔
      ∃ n afterCount v, CompactSize.decodeBounded? bs = some (n, afterCount) ∧
        Array.decode? decodeItem? n.val afterCount = some (v, rest) ∧ v.toList = items := by
  constructor
  · intro h
    unfold decode? at h
    cases hcount : CompactSize.decodeBounded? bs with
    | none => simp [hcount] at h
    | some counted =>
      obtain ⟨n, afterCount⟩ := counted
      cases hitems : Array.decode? decodeItem? n.val afterCount with
      | none => simp [hcount, hitems] at h
      | some read =>
        obtain ⟨v, afterItems⟩ := read
        simp only [hcount, hitems, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨n, afterCount, v, rfl, hitems, rfl⟩
  · rintro ⟨n, afterCount, v, hcount, hitems, rfl⟩
    simp only [decode?, hcount, hitems]

/-- Reading `items.length` items from the encodings of `items` in order, followed by any bytes
`rest`, gives `items` and `rest`, provided what is written for each item of `items` is read
back as the item. -/
private theorem array_decode?_flatten_append_of_map_eq {α : Type}
    {encodeItem? : α → Option (List UInt8)} {decodeItem? : List UInt8 → Option (α × List UInt8)}
    {items : List α}
    (hitem : ∀ item ∈ items, ∀ enc rest, encodeItem? item = some enc →
      decodeItem? (enc ++ rest) = some (item, rest))
    {encodings : List (List UInt8)}
    (hall : items.map encodeItem? = encodings.map some) (rest : List UInt8) :
    Array.decode? decodeItem? items.length (encodings.flatten ++ rest) =
      some (items.toArray.toVector, rest) := by
  induction items generalizing encodings with
  | nil =>
    cases encodings with
    | nil => rfl
    | cons _ _ => simp at hall
  | cons item tail ih =>
    cases encodings with
    | nil => simp at hall
    | cons enc encodings =>
      simp only [List.map_cons, List.cons.injEq] at hall
      -- The same `ih` and goal, with the counts written as `tail.length` and `tail.length + 1`.
      have ih : Array.decode? decodeItem? tail.length (encodings.flatten ++ rest) =
          some (⟨⟨tail⟩, rfl⟩, rest) :=
        ih (fun other hmem => hitem other (List.mem_cons_of_mem _ hmem)) hall.2
      show Array.decode? decodeItem? (tail.length + 1) ((enc :: encodings).flatten ++ rest) =
        some ((⟨⟨item :: tail⟩, rfl⟩ : Vector α (tail.length + 1)), rest)
      simp [Array.decode?, hitem item List.mem_cons_self enc _ hall.1, ih]

/-- Reading what `encode?` writes for `items`, followed by any bytes `rest`, gives `items` and
`rest`, provided what is written for each item of `items`, followed by any bytes, is read back
as the item and those bytes. Nothing is asked of an item that is not in `items`, or of one that
has no encoding. The condition on each item is the conclusion for the list, so a list may be an
item: a list of lists asks only about the items of the lists it holds. -/
theorem decode?_append_of_encode?_eq_some {α : Type} {encodeItem? : α → Option (List UInt8)}
    {decodeItem? : List UInt8 → Option (α × List UInt8)} {items : List α}
    (hitem : ∀ item ∈ items, ∀ enc rest, encodeItem? item = some enc →
      decodeItem? (enc ++ rest) = some (item, rest))
    {enc : List UInt8} (henc : encode? encodeItem? items = some enc)
    (rest : List UInt8) : decode? decodeItem? (enc ++ rest) = some (items, rest) := by
  obtain ⟨hle, encodings, hall, rfl⟩ := encode?_eq_some_iff.mp henc
  rw [List.append_assoc]
  exact decode?_eq_some_iff_exists.mpr ⟨⟨items.length, by omega⟩, _, items.toArray.toVector,
    CompactSize.decodeBounded?_eq_some_iff.mpr rfl,
    array_decode?_flatten_append_of_map_eq hitem hall rest, rfl⟩

/-- The `n` items that are read have encodings, and the bytes are those encodings in order,
followed by the bytes left, provided an item is read only from its own encoding. -/
private theorem exists_eq_flatten_append_of_array_decode?_eq_some {α : Type}
    {encodeItem? : α → Option (List UInt8)} {decodeItem? : List UInt8 → Option (α × List UInt8)}
    (hitem : ∀ bs item rest, decodeItem? bs = some (item, rest) →
      ∃ enc, encodeItem? item = some enc ∧ bs = enc ++ rest)
    {n : Nat} {bs rest : List UInt8} {items : Vector α n}
    (h : Array.decode? decodeItem? n bs = some (items, rest)) :
    ∃ encodings : List (List UInt8), items.toList.map encodeItem? = encodings.map some ∧
      bs = encodings.flatten ++ rest := by
  induction n generalizing bs with
  -- No items: nothing is read, so `rest` is `bs`.
  | zero =>
    simp only [Array.decode?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, rfl⟩
  -- The bytes start with the encoding of the first item, and by induction the bytes after it
  -- are the encodings of the other `n` items followed by `rest`.
  | succ n ih =>
    simp only [Array.decode?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨item, mid, hfirst, tail, after, htail, rfl, rfl⟩ := h
    obtain ⟨enc, henc, rfl⟩ := hitem _ _ _ hfirst
    obtain ⟨encodings, hall, rfl⟩ := ih htail
    refine ⟨enc :: encodings, ?_, by simp⟩
    show encodeItem? item :: tail.toList.map encodeItem? = _
    rw [henc, hall, List.map_cons]

/-- A list is read only from what `encode?` writes for it, followed by the bytes left, provided
an item is read only from its own encoding. Nothing is asked the other way, so an item reader
may refuse some of what its item writer writes. -/
theorem exists_encode?_eq_some_of_decode?_eq_some {α : Type}
    {encodeItem? : α → Option (List UInt8)} {decodeItem? : List UInt8 → Option (α × List UInt8)}
    (hitem : ∀ bs item rest, decodeItem? bs = some (item, rest) →
      ∃ enc, encodeItem? item = some enc ∧ bs = enc ++ rest)
    {bs rest : List UInt8} {items : List α} (h : decode? decodeItem? bs = some (items, rest)) :
    ∃ enc, encode? encodeItem? items = some enc ∧ bs = enc ++ rest := by
  -- The count is the number of items, and the bytes after the count are the encodings of the
  -- items in order, followed by `rest`.
  obtain ⟨⟨n, hn⟩, afterCount, v, hcount, hitems, rfl⟩ := decode?_eq_some_iff_exists.mp h
  dsimp only at v hitems
  -- `v` is some list `l` held as a vector, and `n` is `l.length`.
  obtain ⟨⟨l⟩, rfl⟩ := v
  have hbs := CompactSize.decodeBounded?_eq_some_iff.mp hcount
  obtain ⟨encodings, hall, rfl⟩ := exists_eq_flatten_append_of_array_decode?_eq_some hitem hitems
  refine ⟨_, encode?_eq_some_iff.mpr ⟨Nat.lt_succ_iff.mp hn, encodings, hall, rfl⟩, ?_⟩
  rw [hbs, List.append_assoc]
  rfl

/-- Reading gives `items` and `rest` exactly when the bytes are what `encode?` writes for `items`,
followed by `rest`, provided the same holds for one item. So every list that has an encoding is
read back, no other bytes are read as a list, and each item of a list that is read has an
encoding. The condition on the item is the conclusion for the list, so a list may be an item,
and an item may have no encoding. -/
theorem decode?_eq_some_iff {α : Type} {encodeItem? : α → Option (List UInt8)}
    {decodeItem? : List UInt8 → Option (α × List UInt8)}
    (hitem : ∀ bs item rest, decodeItem? bs = some (item, rest) ↔
      ∃ enc, encodeItem? item = some enc ∧ bs = enc ++ rest)
    {bs rest : List UInt8} {items : List α} :
    decode? decodeItem? bs = some (items, rest) ↔
      ∃ enc, encode? encodeItem? items = some enc ∧ bs = enc ++ rest := by
  constructor
  · exact exists_encode?_eq_some_of_decode?_eq_some fun _ _ _ => (hitem _ _ _).mp
  -- `bs` is what `encode?` writes for `items`, followed by `rest`: each item is read back.
  · rintro ⟨_, henc, rfl⟩
    exact decode?_append_of_encode?_eq_some
      (fun _ _ _ _ hsome => (hitem _ _ _).mpr ⟨_, hsome, rfl⟩) henc rest

/-! ## One spelling, and where a list ends

Neither theorem for a list asks for an item writer: each asks of the item reader what it
concludes for the list reader. An item that has a writer, and is read exactly from its own
encoding, meets both conditions. -/

/-- Two inputs from which the same `n` items are read, with the same bytes left, are the same
bytes, provided the same holds for one item. -/
private theorem eq_of_array_decode?_eq_some {α : Type}
    {decodeItem? : List UInt8 → Option (α × List UInt8)}
    (hitem : ∀ bs₁ bs₂ read,
      decodeItem? bs₁ = some read → decodeItem? bs₂ = some read → bs₁ = bs₂)
    {n : Nat} {bs₁ bs₂ : List UInt8} {read : Vector α n × List UInt8}
    (h₁ : Array.decode? decodeItem? n bs₁ = some read)
    (h₂ : Array.decode? decodeItem? n bs₂ = some read) : bs₁ = bs₂ := by
  induction n generalizing bs₁ bs₂ with
  -- No items: nothing is read, so each input is the bytes left.
  | zero =>
    simp only [Array.decode?, Option.some.injEq] at h₁ h₂
    rw [← h₂, Prod.mk.injEq] at h₁
    exact h₁.2
  -- The other `n` items are the same, so by induction the bytes after the first item are the
  -- same, and then the first item is read with the same bytes left.
  | succ n ih =>
    obtain ⟨items, rest⟩ := read
    simp only [Array.decode?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq, Prod.exists] at h₁ h₂
    obtain ⟨item₁, mid₁, hfirst₁, tail₁, after₁, htail₁, rfl, rfl⟩ := h₁
    obtain ⟨item₂, mid₂, hfirst₂, tail₂, after₂, htail₂, hitems, rfl⟩ := h₂
    have hlist := congrArg Vector.toList hitems
    simp only [Vector.toList, List.cons.injEq] at hlist
    obtain ⟨rfl, htail⟩ := hlist
    obtain rfl : tail₂ = tail₁ := Vector.toList_inj.mp htail
    obtain rfl := ih htail₁ htail₂
    exact hitem _ _ _ hfirst₁ hfirst₂

/-- One spelling: two inputs that are read as the same list, with the same bytes left, are the
same bytes, provided the same holds for one item. No item writer is asked for. The condition
on the item reader is the conclusion for the list reader, so a list may be an item. -/
theorem eq_of_decode?_eq_some {α : Type}
    {decodeItem? : List UInt8 → Option (α × List UInt8)}
    (hitem : ∀ bs₁ bs₂ read,
      decodeItem? bs₁ = some read → decodeItem? bs₂ = some read → bs₁ = bs₂)
    {bs₁ bs₂ : List UInt8} {read : List α × List UInt8}
    (h₁ : decode? decodeItem? bs₁ = some read) (h₂ : decode? decodeItem? bs₂ = some read) :
    bs₁ = bs₂ := by
  obtain ⟨items, rest⟩ := read
  obtain ⟨n₁, after₁, v₁, hcount₁, hitems₁, rfl⟩ := decode?_eq_some_iff_exists.mp h₁
  obtain ⟨n₂, after₂, v₂, hcount₂, hitems₂, hlist⟩ := decode?_eq_some_iff_exists.mp h₂
  -- The two counts are the length of the same list.
  obtain rfl : n₂ = n₁ := by
    have hlength₁ := v₁.length_toList
    have hlength₂ := v₂.length_toList
    rw [hlist] at hlength₂
    exact Fin.ext (by omega)
  obtain rfl : v₂ = v₁ := Vector.toList_inj.mp hlist
  obtain rfl := eq_of_array_decode?_eq_some hitem hitems₁ hitems₂
  exact (CompactSize.decodeBounded?_eq_some_iff.mp hcount₁).trans
    (CompactSize.decodeBounded?_eq_some_iff.mp hcount₂).symm

/-- Bytes added after the input change neither the `n` items read nor where the reading stops,
provided the same holds for one item. -/
private theorem array_decode?_append_of_eq_some {α : Type}
    {decodeItem? : List UInt8 → Option (α × List UInt8)}
    (hitem : ∀ bs item rest more, decodeItem? bs = some (item, rest) →
      decodeItem? (bs ++ more) = some (item, rest ++ more))
    {n : Nat} {bs rest : List UInt8} {items : Vector α n}
    (h : Array.decode? decodeItem? n bs = some (items, rest)) (more : List UInt8) :
    Array.decode? decodeItem? n (bs ++ more) = some (items, rest ++ more) := by
  induction n generalizing bs with
  | zero =>
    simp only [Array.decode?, Option.some.injEq, Prod.mk.injEq] at h ⊢
    exact ⟨h.1, by rw [h.2]⟩
  | succ n ih =>
    simp only [Array.decode?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq, Prod.exists] at h ⊢
    obtain ⟨item, mid, hfirst, tail, after, htail, hitems, rfl⟩ := h
    exact ⟨item, mid ++ more, hitem _ _ _ more hfirst, tail, _, ih htail, hitems, rfl⟩

/-- Agreement on where a list ends: bytes added after the input change neither the list read
nor where the reading stops, provided the same holds for one item. No item writer is asked for.
The condition on the item reader is the conclusion for the list reader, so a list may be an
item. -/
theorem decode?_append_of_decode?_eq_some {α : Type}
    {decodeItem? : List UInt8 → Option (α × List UInt8)}
    (hitem : ∀ bs item rest more, decodeItem? bs = some (item, rest) →
      decodeItem? (bs ++ more) = some (item, rest ++ more))
    {bs rest : List UInt8} {items : List α} (h : decode? decodeItem? bs = some (items, rest))
    (more : List UInt8) : decode? decodeItem? (bs ++ more) = some (items, rest ++ more) := by
  obtain ⟨n, afterCount, v, hcount, hitems, rfl⟩ := decode?_eq_some_iff_exists.mp h
  refine decode?_eq_some_iff_exists.mpr ⟨n, afterCount ++ more, v, ?_,
    array_decode?_append_of_eq_some hitem hitems more, rfl⟩
  rw [CompactSize.decodeBounded?_eq_some_iff] at hcount ⊢
  rw [hcount, List.append_assoc]

/-- One spelling, for an item that is read exactly from its own encoding followed by the bytes
left: two inputs that are read as the same item, with the same bytes left, are the same bytes.
The conclusion is what one spelling for a list asks of its item. -/
theorem eq_of_forall_eq_some_iff {α : Type} {encodeItem? : α → Option (List UInt8)}
    {decodeItem? : List UInt8 → Option (α × List UInt8)}
    (hitem : ∀ bs item rest, decodeItem? bs = some (item, rest) ↔
      ∃ enc, encodeItem? item = some enc ∧ bs = enc ++ rest)
    (bs₁ bs₂ : List UInt8) (read : α × List UInt8)
    (h₁ : decodeItem? bs₁ = some read) (h₂ : decodeItem? bs₂ = some read) : bs₁ = bs₂ := by
  obtain ⟨item, rest⟩ := read
  obtain ⟨enc₁, henc₁, rfl⟩ := (hitem _ _ _).mp h₁
  obtain ⟨enc₂, henc₂, rfl⟩ := (hitem _ _ _).mp h₂
  rw [henc₁, Option.some.injEq] at henc₂
  rw [henc₂]

/-- The same end, for an item that is read exactly from its own encoding followed by the bytes
left: bytes added after the input change neither the item read nor where the reading stops.
The conclusion is what the same end for a list asks of its item. -/
theorem append_of_forall_eq_some_iff {α : Type} {encodeItem? : α → Option (List UInt8)}
    {decodeItem? : List UInt8 → Option (α × List UInt8)}
    (hitem : ∀ bs item rest, decodeItem? bs = some (item, rest) ↔
      ∃ enc, encodeItem? item = some enc ∧ bs = enc ++ rest)
    (bs : List UInt8) (item : α) (rest more : List UInt8)
    (h : decodeItem? bs = some (item, rest)) :
    decodeItem? (bs ++ more) = some (item, rest ++ more) := by
  obtain ⟨enc, henc, rfl⟩ := (hitem _ _ _).mp h
  exact (hitem _ _ _).mpr ⟨enc, henc, List.append_assoc ..⟩

/-! ## The honest count -/

/-- An honest count, for the writer. What `encode?` writes for `items` holds an encoding of
every item: `encodings` has one for each item, in order. The count at the front is read back as
the number of items, and the encodings of exactly those items follow it. -/
theorem decodeBounded?_append_of_encode?_eq_some {α : Type}
    {encodeItem? : α → Option (List UInt8)} {items : List α} {enc : List UInt8}
    (henc : encode? encodeItem? items = some enc) (rest : List UInt8) :
    ∃ n, ∃ encodings : List (List UInt8), items.map encodeItem? = encodings.map some ∧
      CompactSize.decodeBounded? (enc ++ rest) = some (n, encodings.flatten ++ rest) ∧
      n.val = items.length := by
  obtain ⟨hle, encodings, hall, rfl⟩ := encode?_eq_some_iff.mp henc
  refine ⟨⟨items.length, by omega⟩, encodings, hall, ?_, rfl⟩
  rw [List.append_assoc]
  exact CompactSize.decodeBounded?_eq_some_iff.mpr rfl

/-- An honest count, for the reader: a list that is read has as many items as the count at the
front of the bytes says, never fewer. Nothing is asked of the items. -/
theorem decodeBounded?_eq_some_of_decode?_eq_some {α : Type}
    {decodeItem? : List UInt8 → Option (α × List UInt8)} {bs rest : List UInt8}
    {items : List α} (h : decode? decodeItem? bs = some (items, rest)) :
    ∃ n afterCount, CompactSize.decodeBounded? bs = some (n, afterCount) ∧
      n.val = items.length := by
  obtain ⟨n, afterCount, v, hcount, -, rfl⟩ := decode?_eq_some_iff_exists.mp h
  exact ⟨n, afterCount, hcount, v.length_toList.symm⟩

/-! ## The count against the bytes

A count is a claim by whoever writes the bytes. A refusal that compares the count with the bytes
given is safe on every input, for items of at least one byte: a list that is read has fewer
items than bytes were given. -/

/-- A count takes at least one byte to write. -/
private theorem one_le_length_encode (n : Fin (2^64)) : 1 ≤ (CompactSize.encode n).length := by
  unfold CompactSize.encode
  split
  · simp
  · split
    · simp
    · split <;> simp

/-- A list that is read took its bytes from the input: at least `k` for each item, when
reading one item takes at least `k`, and at least one for the count. -/
theorem length_add_mul_lt_of_decode?_eq_some {α : Type}
    {decodeItem? : List UInt8 → Option (α × List UInt8)} {k : Nat}
    (hitem : ∀ bs item rest, decodeItem? bs = some (item, rest) → rest.length + k ≤ bs.length)
    {bs rest : List UInt8} {items : List α} (h : decode? decodeItem? bs = some (items, rest)) :
    rest.length + items.length * k < bs.length := by
  obtain ⟨n, afterCount, v, hcount, hitems, rfl⟩ := decode?_eq_some_iff_exists.mp h
  have hneeds := Array.length_add_mul_le_of_decode?_eq_some hitem hitems
  have hone := one_le_length_encode (n.castLE (by decide))
  rw [CompactSize.decodeBounded?_eq_some_iff.mp hcount, List.length_append,
    Vector.length_toList]
  omega

/-- Bounded work: a count that needs more bytes than follow it is refused, when reading one item
takes at least `k` bytes. So a reader may refuse on the count alone, before any item, and
refuses nothing that a complete reading would accept. -/
theorem decode?_eq_none_of_length_lt {α : Type}
    {decodeItem? : List UInt8 → Option (α × List UInt8)} {k : Nat}
    (hitem : ∀ bs item rest, decodeItem? bs = some (item, rest) → rest.length + k ≤ bs.length)
    {bs afterCount : List UInt8} {n : Fin (CompactSize.MAX_COMPACT_SIZE + 1)}
    (hcount : CompactSize.decodeBounded? bs = some (n, afterCount))
    (hlt : afterCount.length < n.val * k) : decode? decodeItem? bs = none := by
  unfold decode?
  cases hitems : Array.decode? decodeItem? n.val afterCount with
  | none => simp only [hcount, hitems]
  | some read =>
    have hneeds := Array.length_add_mul_le_of_decode?_eq_some hitem hitems
    omega

/-! ## Where the limit decides nothing

`MAX_COMPACT_SIZE` refuses a large count whatever follows it. A refusal by a threshold is safe
only where a complete reading would refuse the same bytes. The theorems here say where that
holds for this limit: items of at least `k` bytes, on fewer than `5 + 0x02000001 * k` bytes. A
block is at most 2,000,000 bytes (Protocol Spec §7.6). -/

/-- The reader with no limit on its count: `decode?` with `CompactSize.decode?` in place of
`CompactSize.decodeBounded?`.

Not stated in the specification, and not a function of `zcash_encoding`. Defined to say where
the limit changes what is read. -/
def decodeUnbounded? {α : Type} (decodeItem? : List UInt8 → Option (α × List UInt8))
    (bs : List UInt8) : Option (List α × List UInt8) :=
  match CompactSize.decode? bs with
  | none => none
  | some (n, rest) =>
    match Array.decode? decodeItem? n.val rest with
    | none => none
    | some (items, rest') => some (items.toList, rest')

/-- The limit only refuses, and refuses exactly the lists above it: the reader with the limit
gives a list exactly when the reader without it gives that list and the list has at most
`MAX_COMPACT_SIZE` items. Nothing is asked of the items or of the number of bytes. -/
theorem decode?_eq_some_iff_decodeUnbounded?_eq_some {α : Type}
    {decodeItem? : List UInt8 → Option (α × List UInt8)} {bs rest : List UInt8}
    {items : List α} :
    decode? decodeItem? bs = some (items, rest) ↔
      decodeUnbounded? decodeItem? bs = some (items, rest) ∧
        items.length ≤ CompactSize.MAX_COMPACT_SIZE := by
  constructor
  · intro h
    obtain ⟨n, afterCount, v, hcount, hitems, rfl⟩ := decode?_eq_some_iff_exists.mp h
    -- The reader without the limit reads the same count.
    have hfull : CompactSize.decode? bs = some (n.castLE (by decide), afterCount) :=
      CompactSize.decode?_eq_some_iff.mpr (CompactSize.decodeBounded?_eq_some_iff.mp hcount)
    refine ⟨by simp only [decodeUnbounded?, hfull, Fin.val_castLE, hitems], ?_⟩
    rw [Vector.length_toList]
    omega
  · rintro ⟨h, hle⟩
    unfold decodeUnbounded? at h
    cases hfull : CompactSize.decode? bs with
    | none => simp [hfull] at h
    | some counted =>
      obtain ⟨n, afterCount⟩ := counted
      cases hitems : Array.decode? decodeItem? n.val afterCount with
      | none => simp [hfull, hitems] at h
      | some read =>
        obtain ⟨v, afterItems⟩ := read
        simp only [hfull, hitems, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        -- The count is the number of items, so the count is within the limit.
        rw [Vector.length_toList] at hle
        simp only [decode?, CompactSize.decodeBounded?, hfull, hle, ↓reduceDIte, hitems]

/-- The count against the bytes needs no limit: the reader without it also refuses a count that
needs more bytes than follow it, when reading one item takes at least `k` bytes. So for items
of at least one byte the limit is not what bounds the items read. -/
theorem decodeUnbounded?_eq_none_of_length_lt {α : Type}
    {decodeItem? : List UInt8 → Option (α × List UInt8)} {k : Nat}
    (hitem : ∀ bs item rest, decodeItem? bs = some (item, rest) → rest.length + k ≤ bs.length)
    {bs afterCount : List UInt8} {n : Fin (2^64)}
    (hcount : CompactSize.decode? bs = some (n, afterCount))
    (hlt : afterCount.length < n.val * k) : decodeUnbounded? decodeItem? bs = none := by
  unfold decodeUnbounded?
  cases hitems : Array.decode? decodeItem? n.val afterCount with
  | none => simp only [hcount, hitems]
  | some read =>
    have hneeds := Array.length_add_mul_le_of_decode?_eq_some hitem hitems
    omega

/-- A count above `0xFFFF` takes at least five bytes to write. -/
private theorem five_le_length_encode {n : Fin (2^64)} (h : 0xFFFF < n.val) :
    5 ≤ (CompactSize.encode n).length := by
  unfold CompactSize.encode
  split
  · omega
  · split
    · omega
    · split <;> simp

/-- The limit decides nothing on fewer than `5 + 0x02000001 * k` bytes, when reading one item
takes at least `k` bytes: the reader with the limit and the reader without it give the same
answer. A count above the limit takes at least five bytes to write and needs at least
`0x02000001 * k` bytes of items after it, so on these bytes both readers refuse it. -/
theorem decode?_eq_decodeUnbounded?_of_length_lt {α : Type}
    {decodeItem? : List UInt8 → Option (α × List UInt8)} {k : Nat}
    (hitem : ∀ bs item rest, decodeItem? bs = some (item, rest) → rest.length + k ≤ bs.length)
    {bs : List UInt8} (hbs : bs.length < 5 + 0x02000001 * k) :
    decode? decodeItem? bs = decodeUnbounded? decodeItem? bs := by
  unfold decode? decodeUnbounded? CompactSize.decodeBounded?
  cases hcount : CompactSize.decode? bs with
  | none => rfl
  | some counted =>
    obtain ⟨n, afterCount⟩ := counted
    by_cases hle : n.val ≤ CompactSize.MAX_COMPACT_SIZE
    -- Within the limit, the two readers are the same function.
    · simp only [hle, ↓reduceDIte]
      cases Array.decode? decodeItem? n.val afterCount <;> rfl
    -- Above the limit, the reader without it needs more bytes than `bs` has.
    · simp only [hle, ↓reduceDIte]
      cases hitems : Array.decode? decodeItem? n.val afterCount with
      | none => rfl
      | some read =>
        exfalso
        obtain ⟨items, afterItems⟩ := read
        have hneeds := Array.length_add_mul_le_of_decode?_eq_some hitem hitems
        have hsplit := CompactSize.decode?_eq_some_iff.mp hcount
        simp only [CompactSize.MAX_COMPACT_SIZE] at hle
        have hfive := five_le_length_encode (n := n) (by omega)
        have hlength : bs.length = (CompactSize.encode n).length + afterCount.length := by
          rw [hsplit, List.length_append]
        have hmul : 0x02000001 * k ≤ n.val * k := Nat.mul_le_mul_right k (by omega)
        omega

-- Items of at least one byte: the limit decides nothing on at most `0x02000005` bytes.
example {α : Type} {decodeItem? : List UInt8 → Option (α × List UInt8)}
    (hitem : ∀ bs item rest, decodeItem? bs = some (item, rest) → rest.length + 1 ≤ bs.length)
    {bs : List UInt8} (hbs : bs.length ≤ 0x02000005) :
    decode? decodeItem? bs = decodeUnbounded? decodeItem? bs :=
  decode?_eq_decodeUnbounded?_of_length_lt hitem (by omega)

/-- The first count above the limit, `0x02000001`.

Not stated in the specification: one more than `MAX_COMPACT_SIZE`. -/
private def firstRefused : Fin (2^64) := ⟨0x02000001, by decide⟩

/-- The bound is exact for items of exactly `k` bytes: on `5 + 0x02000001 * k` bytes there is
an input that the reader with the limit refuses and the reader without it accepts. The input is
the count `0x02000001` and that many items.

So a bound on the bytes and a smallest item are both needed. For items of no bytes the input is
the five bytes of the count. -/
theorem exists_decode?_eq_none_and_decodeUnbounded?_isSome (k : Nat) :
    ∃ bs : List UInt8, bs.length = 5 + 0x02000001 * k ∧
      decode? (Array.decodeBytes? k) bs = none ∧
      (decodeUnbounded? (Array.decodeBytes? k) bs).isSome := by
  -- `0x02000001` items of `k` zero bytes each.
  let items : Vector (Vector UInt8 k) firstRefused.val :=
    Vector.replicate _ (Vector.replicate k 0)
  refine ⟨CompactSize.encode firstRefused ++ (Array.encode Vector.toList items ++ []),
    ?_, ?_, ?_⟩
  · rw [List.length_append, List.append_nil, Array.length_encode_bytes,
      show (CompactSize.encode firstRefused).length = 5 by decide, Nat.mul_comm]
    rfl
  · unfold decode? CompactSize.decodeBounded?
    rw [CompactSize.decode?_encode_append]
    simp only [show ¬ firstRefused.val ≤ CompactSize.MAX_COMPACT_SIZE by decide, ↓reduceDIte]
  · unfold decodeUnbounded?
    rw [CompactSize.decode?_encode_append]
    have hitems := Array.decode?_encode_append
      (fun item rest => (Array.decodeBytes?_eq_some_iff _ item rest).mpr rfl) items []
    simp only [hitems, Option.isSome_some]

/-- Two item readers that agree on fewer than `m` bytes read the same `n` items from fewer than
`m` bytes, when the first leaves no more bytes than it is given. -/
private theorem array_decode?_congr_of_length_lt {α : Type}
    {decodeItem? decodeItem'? : List UInt8 → Option (α × List UInt8)} {m : Nat}
    (hitem : ∀ bs item rest, decodeItem? bs = some (item, rest) → rest.length ≤ bs.length)
    (hsame : ∀ bs : List UInt8, bs.length < m → decodeItem? bs = decodeItem'? bs)
    (n : Nat) {bs : List UInt8} (hbs : bs.length < m) :
    Array.decode? decodeItem? n bs = Array.decode? decodeItem'? n bs := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih =>
    simp only [Array.decode?, ← hsame bs hbs]
    cases hfirst : decodeItem? bs with
    | none => rfl
    | some first =>
      obtain ⟨item, rest⟩ := first
      simp only [Option.bind_eq_bind, Option.bind_some,
        ih (Nat.lt_of_le_of_lt (hitem _ _ _ hfirst) hbs)]

/-- The limit of an item decides nothing either, on few enough bytes. Two item readers that
agree on fewer than `m` bytes give the same list from fewer than `m` bytes, when the first
leaves no more bytes than it is given. So where an item is a list, its reader with the limit
may be exchanged for its reader without, at every depth. -/
theorem decodeUnbounded?_congr_of_length_lt {α : Type}
    {decodeItem? decodeItem'? : List UInt8 → Option (α × List UInt8)} {m : Nat}
    (hitem : ∀ bs item rest, decodeItem? bs = some (item, rest) → rest.length ≤ bs.length)
    (hsame : ∀ bs : List UInt8, bs.length < m → decodeItem? bs = decodeItem'? bs)
    {bs : List UInt8} (hbs : bs.length < m) :
    decodeUnbounded? decodeItem? bs = decodeUnbounded? decodeItem'? bs := by
  unfold decodeUnbounded?
  cases hcount : CompactSize.decode? bs with
  | none => rfl
  | some counted =>
    obtain ⟨n, afterCount⟩ := counted
    have hsplit := CompactSize.decode?_eq_some_iff.mp hcount
    have hlength : afterCount.length < m := by
      rw [hsplit, List.length_append] at hbs
      omega
    simp only [array_decode?_congr_of_length_lt hitem hsame n.val hlength]

/-! ## A list of bytes

An Orchard proof is a count and then that many bytes: Protocol Spec §7.1 gives `proofsOrchard`
the type `byte[sizeProofsOrchard]`. A script is written the same way. The specification does
not state so: §7.1 gives `tx_in` and `tx_out` as "encoded as in Bitcoin". -/

/-- Writes the count of `bytes`, then the bytes. `none` for more than `MAX_COMPACT_SIZE` bytes.

Protocol Spec §7.1 gives `sizeProofsOrchard` before `proofsOrchard`. The limit is not stated in
the specification, as for `encode?`. -/
def encodeBytes? (bytes : List UInt8) : Option (List UInt8) :=
  (CompactSize.encodeBounded? bytes.length).map (· ++ bytes)

/-- Reads a count, then that many bytes, and gives them with the remaining bytes. `none` if the
count is cut short, is not in its shortest form or is above `MAX_COMPACT_SIZE`, or if fewer
bytes are left.

Not stated in the specification: derived as the inverse of the writer. -/
def decodeBytes? (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  match CompactSize.decodeBounded? bs with
  | none => none
  | some (n, rest) =>
    if n.val ≤ rest.length then some (rest.take n.val, rest.drop n.val) else none

example : encodeBytes? [7, 8] = some [2, 7, 8] := by decide
example : decodeBytes? [2, 7, 8, 9] = some ([7, 8], [9]) := by decide
-- The count says 3 and only two bytes follow.
example : decodeBytes? [3, 7, 8] = none := by decide

/-- A list of bytes has an encoding exactly when it has at most `MAX_COMPACT_SIZE` bytes, and
the encoding is the count and then the bytes. -/
private theorem encodeBytes?_eq_some_iff {bytes enc : List UInt8} :
    encodeBytes? bytes = some enc ↔
      ∃ h : bytes.length ≤ CompactSize.MAX_COMPACT_SIZE, enc = CompactSize.encode
        ⟨bytes.length, by simp only [CompactSize.MAX_COMPACT_SIZE] at h; omega⟩ ++ bytes := by
  unfold encodeBytes? CompactSize.encodeBounded?
  by_cases h : bytes.length ≤ CompactSize.MAX_COMPACT_SIZE
  · simp [h, eq_comm]
  · simp [h]

/-- Writing a list of bytes is writing a list of items of one byte, none of them refused. -/
theorem encodeBytes?_eq_encode? (bytes : List UInt8) :
    encodeBytes? bytes = encode? (fun b : UInt8 => some [b]) bytes := by
  simp [encodeBytes?, encode?_eq_map_flatMap]

/-- What is written for a list of bytes is the count's bytes and then one byte for each.
`zcash_encoding` 0.5.1 computes a size for a list of bytes without writing it
(`Vector::serialized_size_of_u8_vec`, `lib.rs:275-278`). -/
theorem length_of_encodeBytes?_eq_some {bytes enc : List UInt8}
    (h : encodeBytes? bytes = some enc) :
    ∃ hle : bytes.length ≤ CompactSize.MAX_COMPACT_SIZE,
      enc.length = (CompactSize.encode
        ⟨bytes.length, by simp only [CompactSize.MAX_COMPACT_SIZE] at hle; omega⟩).length +
          bytes.length := by
  obtain ⟨hle, rfl⟩ := encodeBytes?_eq_some_iff.mp h
  exact ⟨hle, List.length_append⟩

/-- Reading gives `bytes` and `rest` exactly when the input is what `encodeBytes?` writes for
`bytes`, followed by `rest`. Nothing is assumed. The statement is the condition asked of an
item where a list is read exactly from what is written for it, so a list of bytes may be an
item. -/
theorem decodeBytes?_eq_some_iff (bs bytes rest : List UInt8) :
    decodeBytes? bs = some (bytes, rest) ↔
      ∃ enc, encodeBytes? bytes = some enc ∧ bs = enc ++ rest := by
  constructor
  -- `decodeBytes?` accepted `bs`: the count is the number of bytes taken.
  · intro h
    unfold decodeBytes? at h
    cases hcount : CompactSize.decodeBounded? bs with
    | none => simp [hcount] at h
    | some counted =>
      obtain ⟨n, afterCount⟩ := counted
      by_cases hle : n.val ≤ afterCount.length
      · simp only [hcount, hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hbs := CompactSize.decodeBounded?_eq_some_iff.mp hcount
        refine ⟨CompactSize.encode (n.castLE (by decide)) ++ afterCount.take n.val, ?_, ?_⟩
        · unfold encodeBytes?
          rw [List.length_take, Nat.min_eq_left hle, CompactSize.encodeBounded?_eq_some]
          rfl
        · rw [hbs, List.append_assoc, List.take_append_drop]
      · simp [hcount, hle] at h
  -- `bs` is the count of `bytes`, then `bytes`, then `rest`: the count is read back, and
  -- that many bytes are `bytes`.
  · rintro ⟨enc, henc, rfl⟩
    obtain ⟨hle, rfl⟩ := encodeBytes?_eq_some_iff.mp henc
    have hcount : CompactSize.decodeBounded?
        (CompactSize.encode
            ⟨bytes.length, by simp only [CompactSize.MAX_COMPACT_SIZE] at hle; omega⟩ ++
          (bytes ++ rest)) = some (⟨bytes.length, by omega⟩, bytes ++ rest) :=
      CompactSize.decodeBounded?_eq_some_iff.mpr rfl
    unfold decodeBytes?
    rw [List.append_assoc, hcount]
    simp

/-- Reading a list of bytes is reading a list of items of one byte, each given as an item of
`Array.decodeBytes? 1`. -/
theorem decodeBytes?_eq_decode? (bs : List UInt8) :
    decodeBytes? bs = (decode? (Array.decodeBytes? 1) bs).map
      fun read => (read.1.flatMap Vector.toList, read.2) := by
  -- Each reader gives `bytes` and `rest` exactly from the count, the bytes and `rest`.
  apply Option.ext
  rintro ⟨bytes, rest⟩
  -- An item of one byte is read exactly from its byte, and its writer never refuses.
  have hitem : ∀ bs (item : Vector UInt8 1) rest, Array.decodeBytes? 1 bs = some (item, rest) ↔
      ∃ enc, some item.toList = some enc ∧ bs = enc ++ rest := by
    simp [Array.decodeBytes?_eq_some_iff]
  simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq, decodeBytes?_eq_some_iff,
    decode?_eq_some_iff hitem, encode?_eq_map_flatMap, encodeBytes?]
  constructor
  · rintro ⟨enc, henc, rfl⟩
    refine ⟨bytes.map (fun b => #v[b]), rest, ⟨enc, ?_, rfl⟩, ?_, rfl⟩
    · simpa [List.flatMap_map] using henc
    · simp [List.flatMap_map]
  · rintro ⟨items, rest', ⟨enc, henc, rfl⟩, rfl, rfl⟩
    have hlength : (items.flatMap Vector.toList).length = items.length := by
      clear henc
      induction items with
      | nil => rfl
      | cons item tail ih =>
        rw [List.flatMap_cons, List.length_append, Vector.length_toList, ih, List.length_cons,
          Nat.add_comm]
    exact ⟨enc, by rw [hlength]; exact henc, rfl⟩

/-! ## A list of bytes as an item

A list of bytes meets each condition that the theorems for a list ask of an item, with nothing
assumed. A theorem here that states such a condition takes its arguments in the order of the
condition, so the theorem is passed as the condition with nothing around it. -/

/-- A list of lists of bytes is read exactly from what is written for it, followed by the bytes
left. Nothing is assumed: an inner list above the limit has no encoding, and then the outer
list has none. -/
theorem decode?_decodeBytes?_eq_some_iff (bs : List UInt8) (lists : List (List UInt8))
    (rest : List UInt8) :
    decode? decodeBytes? bs = some (lists, rest) ↔
      ∃ enc, encode? encodeBytes? lists = some enc ∧ bs = enc ++ rest :=
  decode?_eq_some_iff decodeBytes?_eq_some_iff

-- Two lists of bytes, one of them empty: the count 2, then each list with its own count.
example : encode? encodeBytes? [[7], []] = some [2, 1, 7, 0] := by decide
example : decode? decodeBytes? [2, 1, 7, 0, 9] = some ([[7], []], [9]) := by decide

/-- One spelling, for a list of bytes: two inputs that are read as the same bytes, with the
same bytes left, are the same input. -/
theorem eq_of_decodeBytes?_eq_some (bs₁ bs₂ : List UInt8) (read : List UInt8 × List UInt8)
    (h₁ : decodeBytes? bs₁ = some read) (h₂ : decodeBytes? bs₂ = some read) : bs₁ = bs₂ :=
  eq_of_forall_eq_some_iff decodeBytes?_eq_some_iff bs₁ bs₂ read h₁ h₂

/-- Where a list of bytes ends: bytes added after the input change neither the bytes read nor
where the reading stops. -/
theorem decodeBytes?_append_of_decodeBytes?_eq_some (bs bytes rest more : List UInt8)
    (h : decodeBytes? bs = some (bytes, rest)) :
    decodeBytes? (bs ++ more) = some (bytes, rest ++ more) :=
  append_of_forall_eq_some_iff decodeBytes?_eq_some_iff bs bytes rest more h

/-- A list of bytes that is read took its bytes from the input: one for each, and at least one
for the count. So a list of bytes is an item of at least one byte. -/
theorem length_add_length_lt_of_decodeBytes?_eq_some {bs bytes rest : List UInt8}
    (h : decodeBytes? bs = some (bytes, rest)) : rest.length + bytes.length < bs.length := by
  obtain ⟨enc, henc, rfl⟩ := (decodeBytes?_eq_some_iff _ _ _).mp h
  obtain ⟨hle, hlength⟩ := length_of_encodeBytes?_eq_some henc
  have hone := one_le_length_encode
    ⟨bytes.length, by simp only [CompactSize.MAX_COMPACT_SIZE] at hle; omega⟩
  rw [List.length_append]
  omega

end Zcash.Encoding.Vector
