import Zcash.Encoding.CompactSize

/-!
# A model of CompactSize in `zcash_encoding` 0.5.1
-/

namespace Zcash.Encoding.CompactSize.Model

/-! ## Stand-ins for what the Rust calls -/

/-- The kinds of `io::Error` the five `CompactSize` functions return. -/
inductive Error where
  /-- `io::ErrorKind::UnexpectedEof`: `read_exact` asked for more bytes than are left. -/
  | unexpectedEof
  /-- `io::ErrorKind::InvalidInput`: every error the crate builds itself. -/
  | invalidInput
  deriving DecidableEq, Repr

/-- A step that reads from the bytes left and gives a value and the bytes left after it, or
fails. Stands in for a function taking `R: Read`, with a byte slice `&[u8]` as the reader. -/
abbrev Read := StateT (List UInt8) (Except Error)

/-- A step that appends to the bytes written so far, or fails. Stands in for a function taking
`W: Write`, with a growable buffer `Vec<u8>` as the writer. -/
abbrev Write := StateT (List UInt8) (Except Error)

/-- `reader.read_exact(&mut buf)` for a `buf` of `k` bytes: the next `k` bytes, or
`UnexpectedEof` when fewer are left (without `std`, `corez` 0.1.1 `src/io/impls.rs:84-92`; with
`std`, the standard library's, which returns the same). -/
def readExact (k : Nat) : Read (Vector UInt8 k) := fun bs =>
  if h : k ≤ bs.length then .ok (⟨(bs.take k).toArray, by simp; omega⟩, bs.drop k)
  else .error .unexpectedEof

/-- `writer.write_all(buf)`: appends `buf`, and never fails (without `std`, `corez` 0.1.1
`src/io/impls.rs:134-137`; with `std`, the standard library's, which does the same). -/
def writeAll (buf : List UInt8) : Write Unit := fun out => .ok ((), out ++ buf)

/-- The number whose little-endian bytes are `bs`. -/
def leNat : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leNat bs

/-- The low `k` bytes of `n`, in little-endian order. -/
def leBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => UInt8.ofNat (n % 256) :: leBytes k (n / 256)

/-- `u16::from_le_bytes`. -/
def u16FromLeBytes (bytes : Vector UInt8 2) : UInt16 := UInt16.ofNat (leNat bytes.toList)

/-- `u32::from_le_bytes`. -/
def u32FromLeBytes (bytes : Vector UInt8 4) : UInt32 := UInt32.ofNat (leNat bytes.toList)

/-- `u64::from_le_bytes`. -/
def u64FromLeBytes (bytes : Vector UInt8 8) : UInt64 := UInt64.ofNat (leNat bytes.toList)

/-- `u16::to_le_bytes`. -/
def u16ToLeBytes (n : UInt16) : List UInt8 := leBytes 2 n.toNat

/-- `u32::to_le_bytes`. -/
def u32ToLeBytes (n : UInt32) : List UInt8 := leBytes 4 n.toNat

/-- `u64::to_le_bytes`. -/
def u64ToLeBytes (n : UInt64) : List UInt8 := leBytes 8 n.toNat

/-- `<T>::try_from(n)` for an unsigned type `T` of `w` bits: `n` when it fits, else nothing. -/
def tryFromUnsigned (w : Nat) (n : UInt64) : Option (Fin (2^w)) :=
  if h : n.toNat < 2^w then some ⟨n.toNat, h⟩ else none

/-! ## The five functions

`u64::from(x)` is `x.toUInt64`. The casts `n as u8`, `n as u16` and `n as u32` are `n.toUInt8`,
`n.toUInt16` and `n.toUInt32`, which keep the low bits as the casts do. -/

/-- `MAX_COMPACT_SIZE`, `src/lib.rs:29`. -/
def MAX_COMPACT_SIZE : UInt32 := 0x02000000

/-- `CompactSize::read_unbounded`, `src/lib.rs:66-104`. -/
def readUnbounded : Read UInt64 := do
  let flagBytes ← readExact 1
  let flag := flagBytes[0]
  if flag < 253 then
    pure flag.toUInt64
  else if flag == 253 then
    let bytes ← readExact 2
    let n := u16FromLeBytes bytes
    if n < 253 then throw .invalidInput else pure n.toUInt64
  else if flag == 254 then
    let bytes ← readExact 4
    let n := u32FromLeBytes bytes
    if n < 0x10000 then throw .invalidInput else pure n.toUInt64
  else
    let bytes ← readExact 8
    let n := u64FromLeBytes bytes
    if n < 0x100000000 then throw .invalidInput else pure n

/-- `CompactSize::read`, `src/lib.rs:49-57`. -/
def read : Read UInt64 := do
  let s ← readUnbounded
  if s > MAX_COMPACT_SIZE.toUInt64 then throw .invalidInput else pure s

/-- `CompactSize::read_t`, `src/lib.rs:108-116`. `tryFrom` is `<T>::try_from`. -/
def readT {T : Type} (tryFrom : UInt64 → Option T) : Read T := do
  let n ← read
  match tryFrom n with
  | some t => pure t
  | none => throw .invalidInput

/-- `CompactSize::write_unbounded`, `src/lib.rs:138-154`. -/
def writeUnbounded (value : UInt64) : Write Unit :=
  if value < 253 then
    writeAll [value.toUInt8]
  else if value ≤ 0xFFFF then do
    writeAll [253]
    writeAll (u16ToLeBytes value.toUInt16)
  else if value ≤ 0xFFFFFFFF then do
    writeAll [254]
    writeAll (u32ToLeBytes value.toUInt32)
  else do
    writeAll [255]
    writeAll (u64ToLeBytes value)

/-- `CompactSize::write`, `src/lib.rs:123-131`. `size` is the Rust's `size as u64`, which loses
nothing when `usize` has at most 64 bits. -/
def write (size : UInt64) : Write Unit :=
  if size > MAX_COMPACT_SIZE.toUInt64 then throw .invalidInput else writeUnbounded size

/-! ## How the stand-ins run -/

/-- Running one step and then the next: the second runs on what the first left, and a failure
of the first is the failure of both. -/
theorem run_bind {α β : Type} (x : Read α) (f : α → Read β) (s : List UInt8) :
    (x >>= f) s = match x s with
      | .ok (a, s') => f a s'
      | .error e => .error e := by
  show (x s >>= fun p => f p.1 p.2) = _
  cases x s <;> rfl

/-- `pure a` gives `a` and leaves the bytes alone. -/
theorem run_pure {α : Type} (a : α) (s : List UInt8) : (pure a : Read α) s = .ok (a, s) := rfl

/-- `throw e` fails with `e`. -/
theorem run_throw {α : Type} (e : Error) (s : List UInt8) : (throw e : Read α) s = .error e := rfl

/-- Running an `if` runs the branch it picks. -/
theorem run_ite {α : Type} (c : Prop) [Decidable c] (x y : Read α) (s : List UInt8) :
    (if c then x else y) s = if c then x s else y s := by
  split <;> rfl

/-- `writeAll` appends its bytes. -/
theorem run_writeAll (buf out : List UInt8) : writeAll buf out = .ok ((), out ++ buf) := rfl

/-- With at least `k` bytes left, `readExact k` gives the first `k` and leaves the others. -/
theorem readExact_ok {k : Nat} {bs : List UInt8} (h : k ≤ bs.length) :
    readExact k bs = .ok (⟨(bs.take k).toArray, by simp; omega⟩, bs.drop k) := by
  simp [readExact, h]

/-- With fewer than `k` bytes left, `readExact k` fails. -/
theorem readExact_error {k : Nat} {bs : List UInt8} (h : ¬ k ≤ bs.length) :
    readExact k bs = .error .unexpectedEof := by
  simp [readExact, h]

/-! ## The stand-ins against `LEOS2IP` and `I2LEOSP` -/

/-- `leNat` is the number `LEOS2IP` reads. -/
theorem leNat_toList {m : Nat} (S : Vector UInt8 m) : leNat S.toList = (LEOS2IP S).val := by
  have foldr (l : List UInt8) : leNat l = l.foldr (fun b acc => b.toNat + 256 * acc) 0 := by
    induction l with
    | nil => rfl
    | cons b t ih => simp [leNat, ih]
  simp [LEOS2IP, foldr]

/-- `k` bytes hold a number below `256^k`. -/
theorem leNat_lt (l : List UInt8) : leNat l < 256 ^ l.length := by
  induction l with
  | nil => simp [leNat]
  | cons b t ih =>
    have hb : b.toNat < 256 := b.toNat_lt
    simp only [leNat, List.length_cons, Nat.pow_succ]
    omega

/-- Two bytes fit in a `u16`, so `u16FromLeBytes` loses nothing. -/
theorem u16FromLeBytes_toNat (bytes : Vector UInt8 2) :
    (u16FromLeBytes bytes).toNat = leNat bytes.toList := by
  have := leNat_lt bytes.toList
  rw [u16FromLeBytes, UInt16.toNat_ofNat']
  simp only [Vector.length_toList] at this
  omega

/-- Four bytes fit in a `u32`, so `u32FromLeBytes` loses nothing. -/
theorem u32FromLeBytes_toNat (bytes : Vector UInt8 4) :
    (u32FromLeBytes bytes).toNat = leNat bytes.toList := by
  have := leNat_lt bytes.toList
  rw [u32FromLeBytes, UInt32.toNat_ofNat']
  simp only [Vector.length_toList] at this
  omega

/-- Eight bytes fit in a `u64`, so `u64FromLeBytes` loses nothing. -/
theorem u64FromLeBytes_toNat (bytes : Vector UInt8 8) :
    (u64FromLeBytes bytes).toNat = leNat bytes.toList := by
  have := leNat_lt bytes.toList
  rw [u64FromLeBytes, UInt64.toNat_ofNat']
  simp only [Vector.length_toList] at this
  omega

/-- `leBytes` writes the bytes `I2LEOSP` writes. -/
theorem leBytes_I2LEOSP (ℓ : Nat) (n : Fin (2^ℓ)) :
    leBytes ((ℓ + 7) / 8) n.val = (I2LEOSP ℓ n).toList := by
  have ofFn (k m : Nat) :
      leBytes k m = List.ofFn (fun i : Fin k => UInt8.ofNat (m / 256 ^ i.val % 256)) := by
    induction k generalizing m with
    | zero => simp [leBytes]
    | succ k ih => simp [leBytes, ih, List.ofFn_succ, Nat.pow_succ', Nat.div_div_eq_div_mul]
  rw [ofFn, I2LEOSP, Vector.toList_ofFn]

/-- What `decodeUInt?` returns, with the value as a natural number written with `leNat`. -/
theorem decodeUInt?_val (ℓ lo : Nat) (hℓ : ℓ ≤ 64) (bs : List UInt8) :
    (decodeUInt? ℓ lo hℓ bs).map (fun p => (p.1.val, p.2)) =
      if ℓ / 8 ≤ bs.length ∧ lo ≤ leNat (bs.take (ℓ / 8)) then
        some (leNat (bs.take (ℓ / 8)), bs.drop (ℓ / 8))
      else none := by
  unfold decodeUInt?
  split
  · rename_i h
    have key : (LEOS2IP (⟨(bs.take (ℓ / 8)).toArray, by simp; omega⟩ : Vector UInt8 (ℓ / 8))).val
        = leNat (bs.take (ℓ / 8)) := by
      rw [← leNat_toList]; simp
    simp only [h, true_and, key]
    split <;> simp [key]
  · rename_i h
    simp [h]

/-! ## Each copy equals its statement

For the readers, both sides are compared as a natural number and the bytes left, with every
error of the copy read as `none`. -/

/-- **`readUnbounded` is `decode?`.** The copy returns the value and the bytes left that
`decode?` returns, and fails exactly when `decode?` gives `none`. -/
theorem readUnbounded_eq_decode? (bs : List UInt8) :
    (readUnbounded bs).toOption.map (fun p => (p.1.toNat, p.2)) =
      (decode? bs).map (fun p => (p.1.val, p.2)) := by
  cases bs with
  | nil => simp [readUnbounded, run_bind, readExact_error, decode?, Except.toOption]
  | cons b rest =>
    -- The first byte is `b`; both sides branch on it.
    have h1 : 1 ≤ (b :: rest).length := by simp
    have hflag : (⟨((b :: rest).take 1).toArray, by simp⟩ : Vector UInt8 1)[0] = b := by simp
    simp only [readUnbounded, run_bind, readExact_ok h1, run_ite, run_pure, run_throw, decode?,
      hflag, List.drop_succ_cons, List.drop_zero]
    by_cases hb : b < 253
    -- Below 253: the byte is the value.
    · have hb' : b ≤ 252 := by
        rw [UInt8.le_iff_toNat_le]; rw [UInt8.lt_iff_toNat_lt] at hb
        simp only [UInt8.toNat_ofNat] at *; omega
      simp [hb, hb', Except.toOption]
    · have hb' : ¬ b ≤ 252 := by
        rw [UInt8.le_iff_toNat_le]; rw [UInt8.lt_iff_toNat_lt] at hb
        simp only [UInt8.toNat_ofNat] at *; omega
      simp only [hb, hb', ↓reduceIte, beq_iff_eq]
      by_cases h253 : b = 253
      -- 253: two more bytes, holding at least 253.
      · simp only [h253, ↓reduceIte]
        rw [decodeUInt?_val]
        by_cases h : 2 ≤ rest.length
        · simp only [readExact_ok h, UInt16.lt_iff_toNat_lt, u16FromLeBytes_toNat,
            Vector.toList_mk]
          by_cases hc : leNat (rest.take 2) < 253
          · have : ¬ 253 ≤ leNat (rest.take 2) := by omega
            simp [hc, this, h, Except.toOption]
          · have : 253 ≤ leNat (rest.take 2) := by omega
            simp [hc, this, h, Except.toOption, u16FromLeBytes_toNat]
        · simp [readExact_error h, h, Except.toOption]
      · simp only [h253, ↓reduceIte]
        by_cases h254 : b = 254
        -- 254: four more bytes, holding at least `0x10000`.
        · simp only [h254, ↓reduceIte]
          rw [decodeUInt?_val]
          by_cases h : 4 ≤ rest.length
          · simp only [readExact_ok h, UInt32.lt_iff_toNat_lt, u32FromLeBytes_toNat,
              Vector.toList_mk]
            by_cases hc : leNat (rest.take 4) < 65536
            · have : ¬ 65536 ≤ leNat (rest.take 4) := by omega
              simp [hc, this, h, Except.toOption]
            · have : 65536 ≤ leNat (rest.take 4) := by omega
              simp [hc, this, h, Except.toOption, u32FromLeBytes_toNat]
          · simp [readExact_error h, h, Except.toOption]
        -- 255: eight more bytes, holding at least `0x100000000`.
        · simp only [h254, ↓reduceIte]
          rw [decodeUInt?_val]
          by_cases h : 8 ≤ rest.length
          · simp only [readExact_ok h, UInt64.lt_iff_toNat_lt, u64FromLeBytes_toNat,
              Vector.toList_mk]
            by_cases hc : leNat (rest.take 8) < 4294967296
            · have : ¬ 4294967296 ≤ leNat (rest.take 8) := by omega
              simp [hc, this, h, Except.toOption]
            · have : 4294967296 ≤ leNat (rest.take 8) := by omega
              simp [hc, this, h, Except.toOption, u64FromLeBytes_toNat]
          · simp [readExact_error h, h, Except.toOption]

/-- **`read` is `decodeBounded?`.** -/
theorem read_eq_decodeBounded? (bs : List UInt8) :
    (read bs).toOption.map (fun p => (p.1.toNat, p.2)) =
      (decodeBounded? bs).map (fun p => (p.1.val, p.2)) := by
  have hu := readUnbounded_eq_decode? bs
  simp only [read, run_bind, run_ite, run_throw, run_pure]
  unfold decodeBounded?
  cases hr : readUnbounded bs with
  -- `readUnbounded` failed, so `decode?` gave `none`.
  | error e =>
    rw [hr] at hu
    have hd : decode? bs = none := by simpa [Except.toOption] using hu.symm
    simp [hd, Except.toOption]
  -- `readUnbounded` read `s`, so `decode?` read the same number: both compare it to the limit.
  | ok p =>
    obtain ⟨s, rest⟩ := p
    rw [hr] at hu
    cases hd : decode? bs with
    | none => rw [hd] at hu; simp [Except.toOption] at hu
    | some q =>
      obtain ⟨n, rest'⟩ := q
      rw [hd] at hu
      simp only [Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hu
      obtain ⟨hs, rfl⟩ := hu
      have hcond : s > MAX_COMPACT_SIZE.toUInt64 ↔ ¬ n.val ≤ CompactSize.MAX_COMPACT_SIZE := by
        rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hs]
        simp [MAX_COMPACT_SIZE, CompactSize.MAX_COMPACT_SIZE]
      by_cases hle : n.val ≤ CompactSize.MAX_COMPACT_SIZE
      · simp [hcond, hle, Except.toOption, hs]
      · simp [hcond, hle, Except.toOption]

/-- **`readT` is `decodeBoundedAs?`**, for an unsigned target type of `w` bits. -/
theorem readT_eq_decodeBoundedAs? (w : Nat) (bs : List UInt8) :
    (readT (tryFromUnsigned w) bs).toOption.map (fun p => (p.1.val, p.2)) =
      (decodeBoundedAs? w bs).map (fun p => (p.1.val, p.2)) := by
  have hr := read_eq_decodeBounded? bs
  simp only [readT, run_bind]
  unfold decodeBoundedAs?
  cases hread : read bs with
  -- `read` failed, so `decodeBounded?` gave `none`.
  | error e =>
    rw [hread] at hr
    have hd : decodeBounded? bs = none := by simpa [Except.toOption] using hr.symm
    simp [hd, Except.toOption]
  -- `read` read `n`, so `decodeBounded?` read the same number: both ask whether it fits.
  | ok p =>
    obtain ⟨n, rest⟩ := p
    rw [hread] at hr
    cases hd : decodeBounded? bs with
    | none => rw [hd] at hr; simp [Except.toOption] at hr
    | some q =>
      obtain ⟨m, rest'⟩ := q
      rw [hd] at hr
      simp only [Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨hn, rfl⟩ := hr
      by_cases hfit : m.val < 2^w
      · simp [tryFromUnsigned, hn, hfit, run_pure, Except.toOption]
      · simp [tryFromUnsigned, hn, hfit, run_throw, Except.toOption]

/-- **`writeUnbounded` is `encode`.** The copy never fails, and appends `encode value`. -/
theorem writeUnbounded_eq_encode (value : UInt64) (out : List UInt8) :
    writeUnbounded value out = .ok ((), out ++ encode ⟨value.toNat, value.toNat_lt⟩) := by
  -- Each row of `encode` writes its number with `leBytes`.
  have e8 (h) : (I2LEOSP 8 ⟨value.toNat, h⟩).toList = leBytes 1 value.toNat :=
    (leBytes_I2LEOSP 8 ⟨_, h⟩).symm
  have e16 (h) : (I2LEOSP 16 ⟨value.toNat, h⟩).toList = leBytes 2 value.toNat :=
    (leBytes_I2LEOSP 16 ⟨_, h⟩).symm
  have e32 (h) : (I2LEOSP 32 ⟨value.toNat, h⟩).toList = leBytes 4 value.toNat :=
    (leBytes_I2LEOSP 32 ⟨_, h⟩).symm
  have e64 (h) : (I2LEOSP 64 ⟨value.toNat, h⟩).toList = leBytes 8 value.toNat :=
    (leBytes_I2LEOSP 64 ⟨_, h⟩).symm
  unfold writeUnbounded encode
  simp only [run_ite, run_bind, run_writeAll, e8, e16, e32, e64, UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le, u16ToLeBytes, u32ToLeBytes, u64ToLeBytes]
  -- In each row the cast keeps the whole value, because the row's test bounds it.
  by_cases c1 : value.toNat ≤ 252
  · have hb : value.toUInt8 = UInt8.ofNat (value.toNat % 256) := by
      rw [← UInt8.toNat_inj]; simp
    simp [c1, show value.toNat < 253 by omega, leBytes, hb]
  · by_cases c2 : value.toNat ≤ 65535
    · have h16 : value.toUInt16.toNat = value.toNat := by
        rw [UInt64.toNat_toUInt16]; omega
      simp [c1, c2, h16, show ¬ value.toNat < 253 by omega]
    · by_cases c3 : value.toNat ≤ 4294967295
      · have h32 : value.toUInt32.toNat = value.toNat := by
          rw [UInt64.toNat_toUInt32]; omega
        simp [c1, c2, c3, h32, show ¬ value.toNat < 253 by omega]
      · simp [c1, c2, c3, show ¬ value.toNat < 253 by omega]

/-- **`write` is `encodeBounded?`.** The copy appends what `encodeBounded?` gives, and fails
with `InvalidInput` exactly when `encodeBounded?` gives `none`. -/
theorem write_eq_encodeBounded? (size : UInt64) (out : List UInt8) :
    write size out = match encodeBounded? size.toNat with
      | some bs => .ok ((), out ++ bs)
      | none => .error .invalidInput := by
  have hcond : size > MAX_COMPACT_SIZE.toUInt64 ↔ ¬ size.toNat ≤ CompactSize.MAX_COMPACT_SIZE := by
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]
    simp [MAX_COMPACT_SIZE, CompactSize.MAX_COMPACT_SIZE]
  unfold write encodeBounded?
  by_cases hle : size.toNat ≤ CompactSize.MAX_COMPACT_SIZE
  · simp [hcond, hle, writeUnbounded_eq_encode]
  · simp [hcond, hle, run_throw]

end Zcash.Encoding.CompactSize.Model
