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

end Zcash.Encoding.Array
