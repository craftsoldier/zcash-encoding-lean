/-!
# CompactSize format

CompactSize, ZIP 204 (Draft): "A variable-length unsigned integer encoding used for lengths and
counts". Protocol Spec §7 uses it without defining it.
-/

namespace Zcash.Encoding.CompactSize

/-- `I2LEOSP_ℓ(n)`, Protocol Spec §5.1: the `⌈ℓ/8⌉` bytes representing `n` in little-endian
order. -/
def I2LEOSP (ℓ : Nat) (n : Fin (2^ℓ)) : Vector UInt8 ((ℓ + 7) / 8) :=
  Vector.ofFn (fun i : Fin ((ℓ + 7) / 8) => UInt8.ofNat (n.val / 256^(i : Nat) % 256))

example : (I2LEOSP 16 300).toList = [44, 1] := rfl

/-- `LEOS2IP_{8m}(S)`, Protocol Spec §5.1: the integer the `m` bytes `S` represent in
little-endian order. -/
def LEOS2IP {m : Nat} (S : Vector UInt8 m) : Fin (2^(8 * m)) :=
  ⟨S.toList.foldr (fun b acc => b.toNat + 256 * acc) 0, by
    have h : ∀ l : List UInt8, l.foldr (fun b acc => b.toNat + 256 * acc) 0 < 2^(8 * l.length) := by
      intro l
      induction l with
      | nil => simp
      | cons b t ih =>
        have hb : b.toNat < 256 := b.toNat_lt
        rw [List.foldr_cons, List.length_cons, Nat.mul_succ, Nat.pow_add]
        omega
    simpa using h S.toList⟩

example : LEOS2IP #v[44, 1] = 300 := by decide

/-- `LEOS2IP` reads back the number `I2LEOSP` writes. -/
theorem LEOS2IP_I2LEOSP (ℓ : Nat) (n : Fin (2^ℓ)) : (LEOS2IP (I2LEOSP ℓ n)).val = n.val := by
  -- Reading back the first `k` bytes of `m` gives the part of `m` that fits in them.
  have digits (k : Nat) : ∀ m : Nat,
      (List.ofFn fun i : Fin k => UInt8.ofNat (m / 256^(i : Nat) % 256)).foldr
        (fun b acc => b.toNat + 256 * acc) 0 = m % 256^k := by
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
      intro m
      simp only [List.ofFn_succ, List.foldr_cons, Fin.val_succ, Nat.pow_succ',
        ← Nat.div_div_eq_div_mul, ih]
      simp [Nat.mod_mul, UInt8.toNat_ofNat']
  -- So reading back all `⌈ℓ/8⌉` bytes of `n` gives `n % 256^⌈ℓ/8⌉`.
  simp only [LEOS2IP, I2LEOSP, Vector.toList_ofFn, digits]
  -- `n` fits in `⌈ℓ/8⌉` bytes, so nothing is cut off.
  apply Nat.mod_eq_of_lt
  calc n.val < 2^ℓ := n.isLt
    _ ≤ 2^(8 * ((ℓ + 7) / 8)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 256^((ℓ + 7) / 8) := by rw [Nat.pow_mul]

/-- `I2LEOSP` writes back the bytes `LEOS2IP` reads. -/
theorem I2LEOSP_LEOS2IP {m : Nat} (S : Vector UInt8 m) :
    (I2LEOSP (8 * m) (LEOS2IP S)).toList = S.toList := by
  -- Byte `i` of the bytes `l` is digit `i` of the number `l` is read as.
  have digit (l : List UInt8) : ∀ i (hi : i < l.length),
      l.foldr (fun b acc => b.toNat + 256 * acc) 0 / 256^i % 256 = l[i].toNat := by
    induction l with
    | nil => intro i hi; simp at hi
    | cons b t ih =>
      intro i hi
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.foldr_cons, List.getElem_cons_succ, Nat.pow_succ',
          ← Nat.div_div_eq_div_mul]
        rw [Nat.mul_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt b.toNat_lt,
          Nat.zero_add]
        exact ih i (by simpa using hi)
  -- So each byte `I2LEOSP` writes is the byte it was read from.
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [I2LEOSP, LEOS2IP, Vector.getElem_toList, Vector.getElem_ofFn]
    rw [digit S.toList i h2, Vector.getElem_toList, UInt8.ofNat_toNat]

end Zcash.Encoding.CompactSize
