/-!
# Array format

A sequence encoded as the concatenation of the encodings of its elements, without its length.
-/

namespace Zcash.Encoding.Array

/-- Concatenates the encodings of the items, in order.

Not stated in the specification. Protocol Spec §7.1 gives `vSpendProofsSapling` items of 192
bytes and a length of `192 · nSpendsSapling` bytes, which leaves room for only the items.
ZIP 225 orders them by index without saying which bytes hold each index. -/
def encode {α : Type} (encodeItem : α → List UInt8) : {n : Nat} → Vector α n → List UInt8
  | 0, _ => []
  | _ + 1, items => encodeItem items[0] ++ encode encodeItem items.tail

example : encode (fun b : UInt8 => [b, b]) #v[1, 2] = [1, 1, 2, 2] := by decide
example : encode (fun b : UInt8 => [b, b]) #v[] = [] := by decide

/-- Reads `n` items in index order and gives them with the remaining bytes, or `none` if any
item cannot be read.

Not stated in the specification: derived as the inverse of the writer. -/
def decode? {α : Type} (decodeItem? : List UInt8 → Option (α × List UInt8)) :
    (n : Nat) → List UInt8 → Option (Vector α n × List UInt8)
  | 0, bs => some (#v[], bs)
  | n + 1, bs => do
    let (item, rest) ← decodeItem? bs
    let (items, rest') ← decode? decodeItem? n rest
    pure (⟨(item :: items.toList).toArray, by simp⟩, rest')

/-- Reading `n` items from the encoding of `items` followed by any bytes `rest` gives `items` and
`rest`, provided the same holds for one item. -/
theorem decode?_encode_append {α : Type} {encodeItem : α → List UInt8}
    {decodeItem? : List UInt8 → Option (α × List UInt8)}
    (hitem : ∀ item rest, decodeItem? (encodeItem item ++ rest) = some (item, rest))
    {n : Nat} (items : Vector α n) (rest : List UInt8) :
    decode? decodeItem? n (encode encodeItem items ++ rest) = some (items, rest) := by
  -- `items` is some list `l` held as a vector, and `n` is `l.length`.
  obtain ⟨⟨l⟩, rfl⟩ := items
  induction l generalizing rest with
  | nil => rfl
  -- `item :: tail`: `hitem` gives back `item`, and by induction the reader gives back `tail`.
  | cons item tail ih =>
    -- The same `ih` and goal, with the counts written as `tail.length` and `tail.length + 1`.
    have ih : ∀ rest, decode? decodeItem? tail.length
        (encode encodeItem (⟨⟨tail⟩, rfl⟩ : Vector α tail.length) ++ rest) =
          some (⟨⟨tail⟩, rfl⟩, rest) := ih
    show decode? decodeItem? (tail.length + 1)
      (encode encodeItem (⟨⟨item :: tail⟩, rfl⟩ : Vector α (tail.length + 1)) ++ rest) = _
    simp [encode, decode?, hitem, ih]

/-- Reading `n` items gives `items` and `rest` only from the encoding of `items` followed by
`rest`, provided the same holds for one item. -/
theorem eq_encode_append_of_decode?_eq_some {α : Type} {encodeItem : α → List UInt8}
    {decodeItem? : List UInt8 → Option (α × List UInt8)}
    (hitem : ∀ bs item rest, decodeItem? bs = some (item, rest) → bs = encodeItem item ++ rest)
    {n : Nat} {bs rest : List UInt8} {items : Vector α n}
    (h : decode? decodeItem? n bs = some (items, rest)) :
    bs = encode encodeItem items ++ rest := by
  induction n generalizing bs with
  -- `n = 0`: nothing was read, so `items` is empty and `rest` is `bs`.
  | zero =>
    simp only [decode?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [encode]
  -- `n + 1`: by `hitem` the bytes start with the encoding of the first item, and by induction
  -- the bytes after it are the encoding of the other `n` items followed by `rest`.
  | succ n ih =>
    simp only [decode?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq, Prod.exists] at h
    -- `tail` is the other `n` items, as a list.
    obtain ⟨item, mid, hfirst, ⟨⟨tail⟩, rfl⟩, after, htail, rfl, rfl⟩ := h
    simp [encode, hitem _ _ _ hfirst, ih htail]

/-- Reading `n` items gives `items` and `rest` exactly when the bytes are the encoding of `items`
followed by `rest`, provided the same holds for one item. So every encoding is read back, and
no other bytes are. -/
theorem decode?_eq_some_iff {α : Type} {encodeItem : α → List UInt8}
    {decodeItem? : List UInt8 → Option (α × List UInt8)}
    (hitem : ∀ bs item rest, decodeItem? bs = some (item, rest) ↔ bs = encodeItem item ++ rest)
    {n : Nat} {bs rest : List UInt8} {items : Vector α n} :
    decode? decodeItem? n bs = some (items, rest) ↔ bs = encode encodeItem items ++ rest :=
  ⟨eq_encode_append_of_decode?_eq_some fun _ _ _ => (hitem _ _ _).mp,
    fun h => h ▸ decode?_encode_append (fun _ _ => (hitem _ _ _).mpr rfl) items rest⟩

/-- Reading `n` items takes at least `n * k` bytes, when reading one item takes at least `k`.
So a count can be at most the number of bytes given, for items of at least one byte. -/
theorem length_add_mul_le_of_decode?_eq_some {α : Type}
    {decodeItem? : List UInt8 → Option (α × List UInt8)} {k : Nat}
    (hitem : ∀ bs item rest, decodeItem? bs = some (item, rest) → rest.length + k ≤ bs.length)
    {n : Nat} {bs rest : List UInt8} {items : Vector α n}
    (h : decode? decodeItem? n bs = some (items, rest)) :
    rest.length + n * k ≤ bs.length := by
  induction n generalizing bs with
  -- No items: nothing is read, so `rest` is `bs`.
  | zero =>
    simp only [decode?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    omega
  -- One item takes at least `k` bytes, and by induction the other `n` take at least `n * k`.
  | succ n ih =>
    cases hfirst : decodeItem? bs with
    | none => simp [decode?, hfirst] at h
    | some first =>
      obtain ⟨item, afterFirst⟩ := first
      cases hothers : decode? decodeItem? n afterFirst with
      | none => simp [decode?, hfirst, hothers] at h
      | some others =>
        obtain ⟨tail, afterOthers⟩ := others
        simp only [decode?, hfirst, hothers, Option.pure_def, Option.bind_eq_bind,
          Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        have hone := hitem _ _ _ hfirst
        have hrest := ih hothers
        rw [Nat.succ_mul]
        omega

/-! ## Items of a fixed number of bytes

Protocol Spec §7.1 gives `vSpendProofsSapling` the type `byte[192] [nSpendsSapling]` and
`vSpendAuthSigsSapling` the type `byte[64] [nSpendsSapling]`. -/

/-- Reads an item of `k` bytes: the next `k` bytes, or `none` if fewer are left.

Not stated in the specification: derived from the item's type, such as `byte[192]` in Protocol
Spec §7.1. -/
def decodeBytes? (k : Nat) (bs : List UInt8) : Option (Vector UInt8 k × List UInt8) :=
  if h : k ≤ bs.length then some (⟨(bs.take k).toArray, by simp; omega⟩, bs.drop k) else none

example : decodeBytes? 2 [1, 2, 3] = some (#v[1, 2], [3]) := by decide
example : decodeBytes? 2 [1, 2] = some (#v[1, 2], []) := by decide
example : decodeBytes? 2 [1] = none := by decide

/-- Reading an item of `k` bytes gives the item and `rest` exactly when the bytes are the item
followed by `rest`. -/
theorem decodeBytes?_eq_some_iff {k : Nat} (bs : List UInt8) (item : Vector UInt8 k)
    (rest : List UInt8) :
    decodeBytes? k bs = some (item, rest) ↔ bs = item.toList ++ rest := by
  constructor
  · intro h
    simp only [decodeBytes?] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    · simp at h
  · rintro rfl
    simp [decodeBytes?, Vector.toList]

/-- Reading an item of `k` bytes takes exactly `k` bytes. So one item of `k` bytes takes at
least `k`, which is what the count of bytes for `n` items asks of an item. -/
theorem length_add_eq_of_decodeBytes?_eq_some {k : Nat} {bs rest : List UInt8}
    {item : Vector UInt8 k} (h : decodeBytes? k bs = some (item, rest)) :
    rest.length + k = bs.length := by
  rw [(decodeBytes?_eq_some_iff _ _ _).mp h, List.length_append, Vector.length_toList,
    Nat.add_comm]

/-- Reading `n` items of `k` bytes gives `items` and `rest` exactly when the bytes are those
items followed by `rest`. Nothing is assumed. -/
theorem decode?_bytes_eq_some_iff {k n : Nat} {bs rest : List UInt8}
    {items : Vector (Vector UInt8 k) n} :
    decode? (decodeBytes? k) n bs = some (items, rest) ↔
      bs = encode Vector.toList items ++ rest :=
  decode?_eq_some_iff decodeBytes?_eq_some_iff

/-- `n` items of `k` bytes are written as `k · n` bytes. Protocol Spec §7.1 gives this length:
`192 · nSpendsSapling` for `vSpendProofsSapling`. -/
theorem length_encode_bytes {k n : Nat} (items : Vector (Vector UInt8 k) n) :
    (encode Vector.toList items).length = k * n := by
  -- `items` is some list `l` held as a vector, and `n` is `l.length`.
  obtain ⟨⟨l⟩, rfl⟩ := items
  induction l with
  | nil => rfl
  | cons item tail ih => simp [encode, ih, Nat.mul_succ, Nat.add_comm]

-- Two items of 2 bytes. The byte after them is left over.
example : decode? (decodeBytes? 2) 2 [1, 2, 3, 4, 5] = some (#v[#v[1, 2], #v[3, 4]], [5]) := by
  decide
-- The third item is cut short. Nothing is returned, not the first two.
example : decode? (decodeBytes? 2) 3 [1, 2, 3, 4, 5] = none := by decide
-- A count of 0 reads nothing.
example : decode? (decodeBytes? 2) 0 [1, 2] = some (#v[], [1, 2]) := by decide
-- A count of 1 where 2 items were written. One is read and the other is left whole. The reader
-- cannot tell that the count is wrong.
example : decode? (decodeBytes? 2) 1 [1, 2, 3, 4] = some (#v[#v[1, 2]], [3, 4]) := by decide
-- Two signatures of 64 bytes, as in `vSpendAuthSigsSapling`, followed by one more byte.
example : decode? (decodeBytes? 64) 2
      (List.replicate 64 0xAA ++ List.replicate 64 0xBB ++ [0x07]) =
    some (#v[Vector.replicate 64 0xAA, Vector.replicate 64 0xBB], [0x07]) := by decide +kernel

end Zcash.Encoding.Array
