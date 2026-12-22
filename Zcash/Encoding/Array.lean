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

end Zcash.Encoding.Array
