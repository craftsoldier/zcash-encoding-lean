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

/-- The bytes ZIP 204's CompactSize table gives for `n`. Its `uint16`, `uint32` and `uint64` are
read as `I2LEOSP`, since ZIP 204 says: "All multi-byte integer types are encoded in little-endian
byte order unless otherwise specified." -/
def encode (n : Fin (2^64)) : List UInt8 :=
  if h : n.val ≤ 252 then                     (I2LEOSP  8 ⟨n, by omega⟩).toList
  else if h : n.val ≤ 0xFFFF then     0xFD :: (I2LEOSP 16 ⟨n, by omega⟩).toList
  else if h : n.val ≤ 0xFFFFFFFF then 0xFE :: (I2LEOSP 32 ⟨n, by omega⟩).toList
  else                                0xFF :: (I2LEOSP 64 n).toList

example : encode 252 = [252] := by decide
example : encode 300 = [0xFD, 44, 1] := by decide
example : encode 1344 = [0xFD, 0x40, 0x05] := by decide
example : encode 0x10000 = [0xFE, 0, 0, 1, 0] := by decide
example : encode 0x100000000 = [0xFF, 0, 0, 0, 0, 1, 0, 0, 0] := by decide

/-- Gives `some (n, rest)` when `bs` is the `ℓ/8` bytes of a value `n` of at least `lo`
(`n` is `LEOS2IP_ℓ` of them) followed by the bytes `rest`. Otherwise gives `none`.

Not stated in the specification. -/
def decodeUInt? (ℓ lo : Nat) (hℓ : ℓ ≤ 64) (bs : List UInt8) : Option (Fin (2^64) × List UInt8) :=
  if h : ℓ / 8 ≤ bs.length then
    let n := LEOS2IP (⟨(bs.take (ℓ / 8)).toArray, by simp; omega⟩ : Vector UInt8 (ℓ / 8))
    if lo ≤ n.val then
      some (n.castLE (Nat.pow_le_pow_right (by decide) (by omega)), bs.drop (ℓ / 8))
    else none
  else none

/-- At the widths 16, 32 and 64, `decodeUInt?` gives `some (n, rest)` exactly when `n` is below
`2^ℓ` and at least `lo`, and `bs` is `I2LEOSP ℓ n` followed by `rest`. -/
theorem decodeUInt?_eq_some_iff {ℓ lo : Nat} {hℓ : ℓ ≤ 64} (hw : ℓ = 16 ∨ ℓ = 32 ∨ ℓ = 64)
    {bs rest : List UInt8} {n : Fin (2^64)} :
    decodeUInt? ℓ lo hℓ bs = some (n, rest) ↔
      ∃ h : n.val < 2^ℓ, lo ≤ n.val ∧ bs = (I2LEOSP ℓ ⟨n.val, h⟩).toList ++ rest := by
  constructor
  · intro h
    simp only [decodeUInt?] at h
    split at h
    · rename_i hlen
      -- The first `ℓ/8` bytes of `bs` are the bytes `I2LEOSP` writes for the number they hold.
      have key := I2LEOSP_LEOS2IP
        (⟨(bs.take (ℓ / 8)).toArray, by simp; omega⟩ : Vector UInt8 (ℓ / 8))
      split at h
      · rename_i hlo
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        -- So `bs`, its first `ℓ/8` bytes followed by the others, is those bytes then `rest`.
        rcases hw with rfl | rfl | rfl
        all_goals
          exact ⟨(LEOS2IP _).isLt, hlo,
            (List.take_append_drop _ bs).symm.trans (congrArg (· ++ _) key.symm)⟩
      · simp at h
    · simp at h
  · rintro ⟨h, hlo, rfl⟩
    -- `I2LEOSP` writes `ℓ/8` bytes, so `decodeUInt?` takes exactly them and leaves `rest`.
    have hl : (I2LEOSP ℓ ⟨n.val, h⟩).toList.length = ℓ / 8 := by
      rcases hw with rfl | rfl | rfl <;> simp
    simp only [decodeUInt?, List.take_left' hl, List.drop_left' hl]
    -- Reading those bytes back gives `n`.
    have hv : (LEOS2IP (⟨(I2LEOSP ℓ ⟨n.val, h⟩).toList.toArray, by simpa using hl⟩ :
        Vector UInt8 (ℓ / 8))).val = n.val := LEOS2IP_I2LEOSP ℓ ⟨n.val, h⟩
    simp [hl, hv, hlo, Fin.ext_iff]

/-- Reads the CompactSize at the front of the bytes `bs`.

Gives `some (n, rest)` when `bs` is a row of ZIP 204's table holding `n`, with `n` at least that
row's first value, followed by the bytes `rest`. Otherwise gives `none`.

The rows' first values are the specification's shortest-form rule. Not stated in the
specification: that bytes cut short give `none`.

Protocol Spec §7.6: "Like other serialized fields of type compactSize, the solutionSize field
MUST be encoded with the minimum number of bytes …, and other encodings MUST be rejected." -/
def decode? : List UInt8 → Option (Fin (2^64) × List UInt8)
  | [] => none
  | b :: rest =>
    if b ≤ 252 then some (⟨b.toNat, by have := b.toNat_lt; omega⟩, rest)
    else if b = 0xFD then decodeUInt? 16 253 (by decide) rest
    else if b = 0xFE then decodeUInt? 32 0x10000 (by decide) rest
    else decodeUInt? 64 0x100000000 (by decide) rest

example : decode? [0xFD, 44, 1, 9] = some (300, [9]) := by decide
example : decode? [0xFD, 44] = none := by decide
example : decode? [0xFD, 5, 0] = none := by decide
example : decode? [] = none := by decide
example : decode? [0xFE, 0, 0, 1, 0] = some (0x10000, []) := by decide
example : decode? [0xFE, 5, 0, 0, 0] = none := by decide
example : decode? [0xFF, 0, 0, 0, 0, 1, 0, 0, 0] = some (0x100000000, []) := by decide
example : decode? [0xFF, 5, 0, 0, 0, 0, 0, 0, 0] = none := by decide
example : decode? [0xFD, 0x40, 0x05] = some (1344, []) := by decide
example : decode? [0xFE, 0x40, 0x05, 0, 0] = none := by decide
example : decode? [0xFF, 0x40, 0x05, 0, 0, 0, 0, 0, 0] = none := by decide

/-- **Round trip.** `decode? bs` gives `some (n, rest)` exactly when `bs` is `encode n` followed
by `rest`. So `decode?` accepts every encoding `encode` writes and no other bytes. -/
theorem decode?_eq_some_iff {bs rest : List UInt8} {n : Fin (2^64)} :
    decode? bs = some (n, rest) ↔ bs = encode n ++ rest := by
  -- The one byte `I2LEOSP` writes for a number below 256 is that number.
  have one (m : Fin (2^8)) : (I2LEOSP 8 m).toList = [UInt8.ofNat m.val] := by
    rw [I2LEOSP, Vector.toList_ofFn]
    show List.ofFn (n := 1) _ = _
    simp [List.ofFn_succ, ← UInt8.toNat_inj]
  constructor
  -- `decode?` accepted `bs`: each row of `decode?` puts `n` in the same row of `encode`.
  · intro h
    match bs with
    | [] => simp [decode?] at h
    | b :: t =>
      simp only [decode?] at h
      split at h
      · rename_i hb
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hb' : b.toNat ≤ 252 := UInt8.le_iff_toNat_le.mp hb
        simp [encode, hb', one]
      · split at h
        · rename_i hb
          obtain ⟨hn, hlo, rfl⟩ := (decodeUInt?_eq_some_iff (by decide)).mp h
          simp [encode, show ¬ n.val ≤ 252 by omega, show n.val ≤ 0xFFFF by omega, hb]
        · split at h
          · rename_i hb
            obtain ⟨hn, hlo, rfl⟩ := (decodeUInt?_eq_some_iff (by decide)).mp h
            simp [encode, show ¬ n.val ≤ 252 by omega, show ¬ n.val ≤ 0xFFFF by omega,
              show n.val ≤ 0xFFFFFFFF by omega, hb]
          · rename_i hb1 hb2 hb3
            obtain ⟨hn, hlo, rfl⟩ := (decodeUInt?_eq_some_iff (by decide)).mp h
            -- A first byte that is not below 253, not 253 and not 254 is 255.
            have hb : b = 0xFF := by
              have := b.toNat_lt
              rw [UInt8.le_iff_toNat_le] at hb1
              rw [← UInt8.toNat_inj] at hb2 hb3 ⊢
              simp only [UInt8.toNat_ofNat] at *
              omega
            simp [encode, show ¬ n.val ≤ 252 by omega, show ¬ n.val ≤ 0xFFFF by omega,
              show ¬ n.val ≤ 0xFFFFFFFF by omega, hb]
  -- `bs` is `encode n ++ rest`: each row of `encode` is read by the same row of `decode?`.
  · rintro rfl
    unfold encode
    split
    · rename_i h
      have h1 : (UInt8.ofNat n.val).toNat = n.val := by
        rw [UInt8.toNat_ofNat']; omega
      have h2 : UInt8.ofNat n.val ≤ 252 := UInt8.le_iff_toNat_le.mpr (by rw [h1]; exact h)
      simp [one, decode?, h2, h1]
    · split
      · rw [List.cons_append, decode?, ite_eq_right (by decide), ite_eq_left rfl]
        exact (decodeUInt?_eq_some_iff (ℓ := 16) (by decide)).mpr ⟨by omega, by omega, rfl⟩
      · split
        · rw [List.cons_append, decode?, ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_left rfl]
          exact (decodeUInt?_eq_some_iff (ℓ := 32) (by decide)).mpr ⟨by omega, by omega, rfl⟩
        · rw [List.cons_append, decode?, ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_right (by decide)]
          exact (decodeUInt?_eq_some_iff (ℓ := 64) (by decide)).mpr ⟨n.isLt, by omega, rfl⟩

/-- `decode?` reads back the number `encode` writes, and leaves the bytes after it. -/
theorem decode?_encode_append (n : Fin (2^64)) (rest : List UInt8) :
    decode? (encode n ++ rest) = some (n, rest) :=
  decode?_eq_some_iff.mpr rfl

/-- The largest value that `zcash_encoding` 0.5.1's `CompactSize::read` and `write` accept.

Not stated in the specification, which sets no limit. -/
def MAX_COMPACT_SIZE : Nat := 0x02000000

/-- Reads the CompactSize at the front of `bs`, like `decode?`, but rejects a value above
`MAX_COMPACT_SIZE`. -/
def decodeBounded? (bs : List UInt8) : Option (Fin (MAX_COMPACT_SIZE + 1) × List UInt8) :=
  match decode? bs with
  | some (n, rest) =>
    if h : n.val ≤ MAX_COMPACT_SIZE then some (⟨n.val, by omega⟩, rest) else none
  | none => none

example : decodeBounded? [0xFE, 0, 0, 0, 2] = some (0x02000000, []) := by decide
example : decode? [0xFE, 1, 0, 0, 2] = some (0x02000001, []) := by decide
example : decodeBounded? [0xFE, 1, 0, 0, 2] = none := by decide

/-- The CompactSize bytes for `n`, like `encode`, but gives `none` for a value above
`MAX_COMPACT_SIZE`. -/
def encodeBounded? (n : Nat) : Option (List UInt8) :=
  if h : n ≤ MAX_COMPACT_SIZE then some (encode ⟨n, by simp only [MAX_COMPACT_SIZE] at h; omega⟩)
  else none

example : encodeBounded? 0x02000000 = some [0xFE, 0, 0, 0, 2] := by decide
example : encodeBounded? 0x02000001 = none := by decide

/-- `encodeBounded?` writes what `encode` writes, for a value within `MAX_COMPACT_SIZE`. -/
theorem encodeBounded?_eq_some (n : Fin (MAX_COMPACT_SIZE + 1)) :
    encodeBounded? n.val = some (encode (n.castLE (by decide))) := by
  have hle : n.val ≤ MAX_COMPACT_SIZE := by omega
  simp [encodeBounded?, hle, Fin.castLE]

/-- `decodeBounded? bs` gives `some (n, rest)` exactly when `bs` is `encode n` followed by `rest`,
for `n` within `MAX_COMPACT_SIZE`. -/
theorem decodeBounded?_eq_some_iff {bs rest : List UInt8} {n : Fin (MAX_COMPACT_SIZE + 1)} :
    decodeBounded? bs = some (n, rest) ↔ bs = encode (n.castLE (by decide)) ++ rest := by
  have hle : n.val ≤ MAX_COMPACT_SIZE := by omega
  -- `decode?` reads the same value, and that value is within the limit.
  rw [← decode?_eq_some_iff]
  unfold decodeBounded?
  cases decode? bs with
  | none => simp
  | some read =>
    obtain ⟨value, after⟩ := read
    by_cases hvalue : value.val ≤ MAX_COMPACT_SIZE
    · simp [hvalue, Fin.ext_iff]
    · simp [hvalue, Fin.ext_iff]; omega

/-- Reads the CompactSize at the front of `bs`, like `decodeBounded?`, but rejects a value that
does not fit in `w` bits.

Not stated in the specification. It is what `zcash_encoding` 0.5.1's `CompactSize::read_t` does
for an unsigned target type of `w` bits. -/
def decodeBoundedAs? (w : Nat) (bs : List UInt8) : Option (Fin (2^w) × List UInt8) :=
  match decodeBounded? bs with
  | some (n, rest) => if h : n.val < 2^w then some (⟨n.val, h⟩, rest) else none
  | none => none

example : decodeBoundedAs? 32 [0xFD, 0x40, 0x05, 9] = some (1344, [9]) := by decide
example : decodeBoundedAs? 8 [0xFD, 0xFF, 0x00] = some (255, []) := by decide
example : decodeBoundedAs? 8 [0xFD, 0x00, 0x01] = none := by decide
example : decodeBoundedAs? 25 [0xFE, 0, 0, 0, 2] = none := by decide
example : decodeBoundedAs? 26 [0xFE, 0, 0, 0, 2] = some (0x02000000, []) := by decide
example : decodeBoundedAs? 26 [0xFE, 1, 0, 0, 2] = none := by decide
example : decodeBoundedAs? 32 [0xFD, 0xFC, 0x00] = none := by decide

/-- `decodeBoundedAs? w` gives `some (n, rest)` exactly when `n` is within `MAX_COMPACT_SIZE` and
`bs` is `encode n` followed by `rest`. -/
theorem decodeBoundedAs?_eq_some_iff {w : Nat} {bs rest : List UInt8} {n : Fin (2^w)} :
    decodeBoundedAs? w bs = some (n, rest) ↔
      ∃ h : n.val ≤ MAX_COMPACT_SIZE,
        bs = encode ⟨n.val, by simp only [MAX_COMPACT_SIZE] at h; omega⟩ ++ rest := by
  -- Within the limit, `bs` is `encode n ++ rest` exactly when `decodeBounded?` reads `n`.
  have bounded (h : n.val ≤ MAX_COMPACT_SIZE) :
      bs = encode ⟨n.val, by simp only [MAX_COMPACT_SIZE] at h; omega⟩ ++ rest ↔
        decodeBounded? bs = some (⟨n.val, by omega⟩, rest) :=
    (decodeBounded?_eq_some_iff (n := ⟨n.val, by omega⟩)).symm
  unfold decodeBoundedAs?
  constructor
  -- `decodeBoundedAs?` gave `n`: then `decodeBounded?` read the same `n`, within the limit.
  · intro hread
    split at hread
    · rename_i value after hbounded
      split at hread
      · simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at hread
        obtain ⟨hvalue, rfl⟩ := hread
        have hle : n.val ≤ MAX_COMPACT_SIZE := by omega
        refine ⟨hle, (bounded hle).mpr ?_⟩
        rw [hbounded]
        simp [Fin.ext_iff, hvalue]
      · simp at hread
    · simp at hread
  -- `bs` is `encode n ++ rest`: then `decodeBounded?` reads `n`, which fits in `w` bits.
  · rintro ⟨hle, hbs⟩
    rw [(bounded hle).mp hbs]
    simp

/-- At a width of at least 26 bits, `decodeBoundedAs?` rejects exactly what `decodeBounded?`
rejects. -/
theorem decodeBoundedAs?_eq_none_iff {w : Nat} (hw : 26 ≤ w) {bs : List UInt8} :
    decodeBoundedAs? w bs = none ↔ decodeBounded? bs = none := by
  -- A value within the limit is below `2^26`, so it fits in `w` bits.
  have fits (value : Fin (MAX_COMPACT_SIZE + 1)) : value.val < 2^w :=
    calc value.val < 2^26 := by have := value.isLt; simp only [MAX_COMPACT_SIZE] at this; omega
      _ ≤ 2^w := Nat.pow_le_pow_right (by decide) hw
  unfold decodeBoundedAs?
  cases decodeBounded? bs with
  | none => simp
  | some read => simp [fits read.1]

end Zcash.Encoding.CompactSize
