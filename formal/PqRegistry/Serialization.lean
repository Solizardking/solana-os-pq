import PqRegistry.Record
import PqRegistry.Instruction

/-!
# Serialization properties of the 120-byte record and instruction data
-/

namespace PqRegistry

theorem leBytes_length (w n : Nat) : (leBytes w n).length = w := by
  simp [leBytes]

theorem flatMap_leBytes_length (l : List Nat) :
    (l.flatMap (leBytes 2)).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons x t ih => simp [List.flatMap_cons, leBytes_length, ih]; omega

theorem validateSchemes_length {l : List Nat} (h : validSchemes l = true) :
    0 < l.length ∧ l.length ≤ MAX_KEYS := by
  unfold validSchemes validateSchemes at h
  by_cases h1 : l.isEmpty
  · simp [h1, Except.isOk, Except.toBool] at h
  by_cases h2 : l.length > MAX_KEYS
  · simp [h1, h2, Except.isOk, Except.toBool] at h
  constructor
  · cases l with
    | nil => simp at h1
    | cons => simp
  · omega

/-- The record a well-formed `RegistryRecord` packs to is exactly 120 bytes. -/
theorem encode_length {r : Record} (h : r.WF) : (encode r).length = RECORD_LEN := by
  obtain ⟨ha, hc, hs, -⟩ := h
  have hl := validateSchemes_length hs
  unfold encode
  simp only [List.length_append, flatMap_leBytes_length, leBytes_length, zeros,
    List.length_replicate, ha, hc, DISC, List.length_cons, List.length_nil]
  unfold RECORD_LEN
  unfold MAX_KEYS at *
  omega

/-- Anything `decode` accepts is exactly 120 bytes long. -/
theorem decode_length {b : Bytes} {r : Record} (h : decode b = some r) :
    b.length = RECORD_LEN := by
  unfold decode at h
  by_cases hl : b.length ≠ RECORD_LEN
  · simp [hl] at h
  · simpa using hl

/-- `leBytes` peels its least-significant byte off the front. -/
theorem leBytes_succ (w n : Nat) :
    leBytes (w + 1) n = UInt8.ofNat (n % 256) :: leBytes w (n / 256) := by
  unfold leBytes
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp [Nat.pow_zero]
  · apply List.map_congr_left
    intro i _
    have hdiv : n / 256 ^ (i + 1) = (n / 256) / 256 ^ i := by
      rw [Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm (256 ^ i) 256]
    simp only [Function.comp_apply, hdiv]

/-- Little-endian round trip. -/
theorem readLe_leBytes (w n : Nat) (h : n < 256 ^ w) : readLe (leBytes w n) = n := by
  induction w generalizing n with
  | zero =>
    simp only [Nat.pow_zero, Nat.lt_one_iff] at h
    subst h; rfl
  | succ w ih =>
    have hlt : n / 256 < 256 ^ w := by
      rw [Nat.pow_succ, Nat.mul_comm] at h; exact Nat.div_lt_of_lt_mul h
    rw [leBytes_succ, readLe, ih (n / 256) hlt]
    simp only [UInt8.toNat_ofNat']
    omega

/-- `readLe` of `k` bytes is below `256 ^ k`. -/
theorem readLe_lt (bs : Bytes) : readLe bs < 256 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b t ih =>
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    simp only [readLe, List.length_cons, Nat.pow_succ]
    omega

/-- Length of a slice. -/
theorem slice_length (b : Bytes) (o n : Nat) : (slice b o n).length = min n (b.length - o) := by
  simp [slice, List.length_take, List.length_drop]

/-- `readLe` of a slice of width `n` is below `256 ^ n`. -/
theorem readLe_slice_lt (b : Bytes) (o n : Nat) : readLe (slice b o n) < 256 ^ n := by
  have h1 := readLe_lt (slice b o n)
  rw [slice_length] at h1
  exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (Nat.min_le_left n _))


theorem slice_append_add (a b : Bytes) (o n : Nat) :
    slice (a ++ b) (a.length + o) n = slice b o n := by
  unfold slice
  rw [List.drop_append]
  simp [List.drop_of_length_le (Nat.le_add_right a.length o)]

theorem slice_append_left (a b : Bytes) (o n : Nat) (h : o + n ≤ a.length) :
    slice (a ++ b) o n = slice a o n := by
  have ho : o ≤ a.length := Nat.le_trans (Nat.le_add_right o n) h
  have hn : n ≤ (a.drop o).length := by rw [List.length_drop]; omega
  unfold slice
  rw [List.drop_append, Nat.sub_eq_zero_of_le ho, List.drop_zero,
    List.take_append_of_le_length hn]

theorem flatMap_leBytes_block (l : List Nat) {i : Nat} (hi : i < l.length) :
    slice (l.flatMap (leBytes 2)) (2 * i) 2 = leBytes 2 l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x t ih =>
    cases i with
    | zero =>
      unfold slice
      simp only [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
      rw [List.take_append_of_le_length (by simp [leBytes_length]),
        List.take_of_length_le (by simp [leBytes_length])]
    | succ i =>
      have hi' : i < t.length := by
        simp only [List.length_cons] at hi; omega
      have h2 : 2 * (i + 1) = (leBytes 2 x).length + 2 * i := by
        rw [leBytes_length]; omega
      rw [List.flatMap_cons, h2, slice_append_add, List.getElem_cons_succ]
      exact ih hi'

theorem map_range_readLe_flatMap (l : List Nat) (hl : ∀ x ∈ l, x < 2 ^ 16) :
    (List.range l.length).map (fun i => readLe (slice (l.flatMap (leBytes 2)) (2 * i) 2)) = l := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    rw [List.getElem_map, List.getElem_range, flatMap_leBytes_block l hi2]
    have h2 : (256 : Nat) ^ 2 = 2 ^ 16 := by decide
    have h := hl l[i] (List.getElem_mem hi2)
    exact readLe_leBytes 2 l[i] (by omega)

theorem take_slice_zero (a b : Bytes) : slice (a ++ b) 0 a.length = a := by
  unfold slice; rw [List.drop_zero, List.take_left]

theorem encode_eq_head (r : Record) :
    encode r = DISC ++ ([VERSION, UInt8.ofNat r.schemes.length] ++ zeros 6 ++
      r.authority ++ r.commitment ++ r.schemes.flatMap (leBytes 2) ++
      zeros (2 * (MAX_KEYS - r.schemes.length)) ++
      leBytes 8 r.deposit ++ leBytes 8 r.registeredSlot ++ leBytes 8 r.updatedSlot) := rfl

theorem encode_eq80' (r : Record) :
    encode r = (DISC ++ [VERSION, UInt8.ofNat r.schemes.length] ++ zeros 6 ++
        r.authority ++ r.commitment) ++
      (r.schemes.flatMap (leBytes 2) ++ (zeros (2 * (MAX_KEYS - r.schemes.length)) ++
        (leBytes 8 r.deposit ++ (leBytes 8 r.registeredSlot ++ leBytes 8 r.updatedSlot)))) := by
  unfold encode; simp only [List.append_assoc]

theorem encode_eq96 (r : Record) :
    encode r = ((DISC ++ [VERSION, UInt8.ofNat r.schemes.length] ++ zeros 6 ++
        r.authority ++ r.commitment) ++
      (r.schemes.flatMap (leBytes 2) ++ zeros (2 * (MAX_KEYS - r.schemes.length)))) ++
      (leBytes 8 r.deposit ++ (leBytes 8 r.registeredSlot ++ leBytes 8 r.updatedSlot)) := by
  unfold encode; simp only [List.append_assoc]

theorem encode_eq104 (r : Record) :
    encode r = (((DISC ++ [VERSION, UInt8.ofNat r.schemes.length] ++ zeros 6 ++
        r.authority ++ r.commitment) ++
      (r.schemes.flatMap (leBytes 2) ++ zeros (2 * (MAX_KEYS - r.schemes.length)))) ++
      leBytes 8 r.deposit) ++
      (leBytes 8 r.registeredSlot ++ leBytes 8 r.updatedSlot) := by
  unfold encode; simp only [List.append_assoc]

theorem encode_eq112 (r : Record) :
    encode r = ((((DISC ++ [VERSION, UInt8.ofNat r.schemes.length] ++ zeros 6 ++
        r.authority ++ r.commitment) ++
      (r.schemes.flatMap (leBytes 2) ++ zeros (2 * (MAX_KEYS - r.schemes.length)))) ++
      leBytes 8 r.deposit) ++ leBytes 8 r.registeredSlot) ++
      leBytes 8 r.updatedSlot := by
  unfold encode; simp only [List.append_assoc]

theorem encode_eqpad (r : Record) :
    encode r = ((DISC ++ [VERSION, UInt8.ofNat r.schemes.length] ++ zeros 6 ++
        r.authority ++ r.commitment) ++ r.schemes.flatMap (leBytes 2)) ++
      (zeros (2 * (MAX_KEYS - r.schemes.length)) ++
        (leBytes 8 r.deposit ++ (leBytes 8 r.registeredSlot ++ leBytes 8 r.updatedSlot))) := by
  unfold encode; simp only [List.append_assoc]

theorem slice_encode_head (r : Record) : slice (encode r) 0 8 = DISC := by
  rw [encode_eq_head, slice_append_left _ _ _ _ (by simp [DISC] : (0 : Nat) + 8 ≤ DISC.length)]
  decide

theorem getElem8_encode (r : Record) : (encode r)[8]! = VERSION := by
  simp [encode, DISC, zeros]

theorem getElem9_encode (r : Record) :
    (encode r)[9]! = UInt8.ofNat r.schemes.length := by
  simp [encode, DISC, zeros]

theorem slice_encode_zeros6 (r : Record) : slice (encode r) 10 6 = zeros 6 := by
  simp [encode, slice, DISC, zeros, List.drop_append, List.take_append]

theorem slice_encode_authority {r : Record} (h : r.WF) :
    slice (encode r) 16 32 = r.authority := by
  obtain ⟨ha, -, -, -⟩ := h
  simp [encode, slice, ha, DISC, zeros, List.drop_append, List.take_append]

theorem slice_encode_commitment {r : Record} (h : r.WF) :
    slice (encode r) 48 32 = r.commitment := by
  obtain ⟨ha, hc, -, -⟩ := h
  simp [encode, slice, ha, hc, DISC, zeros, List.drop_append, List.take_append]

theorem slice_encode_block {r : Record} (h : r.WF) {i : Nat} (hi : i < r.schemes.length) :
    slice (encode r) (80 + 2 * i) 2 = leBytes 2 r.schemes[i] := by
  have hP : (DISC ++ [VERSION, UInt8.ofNat r.schemes.length] ++ zeros 6 ++
      r.authority ++ r.commitment).length = 80 := by
    simp [DISC, zeros, h.1, h.2.1]
  rw [encode_eq80', show 80 + 2 * i =
      (DISC ++ [VERSION, UInt8.ofNat r.schemes.length] ++ zeros 6 ++
        r.authority ++ r.commitment).length + 2 * i by omega,
    slice_append_add,
    slice_append_left (r.schemes.flatMap (leBytes 2)) _ (2 * i) 2
      (by rw [flatMap_leBytes_length]; omega),
    flatMap_leBytes_block _ hi]

theorem decode_schemes_map {r : Record} (h : r.WF) :
    (List.range r.schemes.length).map
      (fun i => readLe (slice (encode r) (80 + 2 * i) 2)) = r.schemes := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    rw [List.getElem_map, List.getElem_range, slice_encode_block h hi2]
    have h2 : (256 : Nat) ^ 2 = 2 ^ 16 := by decide
    have hlt := h.2.2.2.1 r.schemes[i] (List.getElem_mem hi2)
    exact readLe_leBytes 2 r.schemes[i] (by omega)

theorem slice_encode_deposit {r : Record} (h : r.WF) :
    slice (encode r) 96 8 = leBytes 8 r.deposit := by
  have hfm : (r.schemes.flatMap (leBytes 2)).length = 2 * r.schemes.length :=
    flatMap_leBytes_length _
  have hP : ((DISC ++ [VERSION, UInt8.ofNat r.schemes.length] ++ zeros 6 ++
        r.authority ++ r.commitment) ++
      (r.schemes.flatMap (leBytes 2) ++ zeros (2 * (MAX_KEYS - r.schemes.length)))).length = 96 := by
    have hmk : MAX_KEYS = 8 := rfl
    have hlen := (validateSchemes_length h.2.2.1).2
    simp [DISC, zeros, h.1, h.2.1, hfm, leBytes_length]
    omega
  rw [encode_eq96, show (96 : Nat) =
      ((DISC ++ [VERSION, UInt8.ofNat r.schemes.length] ++ zeros 6 ++
        r.authority ++ r.commitment) ++
        (r.schemes.flatMap (leBytes 2) ++ zeros (2 * (MAX_KEYS - r.schemes.length)))).length + 0
      by omega,
    slice_append_add]
  simp [slice, List.drop_append, List.take_append, leBytes_length]

theorem slice_encode_reg {r : Record} (h : r.WF) :
    slice (encode r) 104 8 = leBytes 8 r.registeredSlot := by
  have hfm : (r.schemes.flatMap (leBytes 2)).length = 2 * r.schemes.length :=
    flatMap_leBytes_length _
  have hP : (((DISC ++ [VERSION, UInt8.ofNat r.schemes.length] ++ zeros 6 ++
        r.authority ++ r.commitment) ++
      (r.schemes.flatMap (leBytes 2) ++ zeros (2 * (MAX_KEYS - r.schemes.length)))) ++
      leBytes 8 r.deposit).length = 104 := by
    have hmk : MAX_KEYS = 8 := rfl
    have hlen := (validateSchemes_length h.2.2.1).2
    simp [DISC, zeros, h.1, h.2.1, hfm, leBytes_length]
    omega
  rw [encode_eq104, show (104 : Nat) =
      (((DISC ++ [VERSION, UInt8.ofNat r.schemes.length] ++ zeros 6 ++
        r.authority ++ r.commitment) ++
        (r.schemes.flatMap (leBytes 2) ++ zeros (2 * (MAX_KEYS - r.schemes.length)))) ++
        leBytes 8 r.deposit).length + 0
      by omega,
    slice_append_add]
  simp [slice, List.drop_append, List.take_append, leBytes_length]

theorem slice_encode_upd {r : Record} (h : r.WF) :
    slice (encode r) 112 8 = leBytes 8 r.updatedSlot := by
  have hfm : (r.schemes.flatMap (leBytes 2)).length = 2 * r.schemes.length :=
    flatMap_leBytes_length _
  have hP : ((((DISC ++ [VERSION, UInt8.ofNat r.schemes.length] ++ zeros 6 ++
        r.authority ++ r.commitment) ++
      (r.schemes.flatMap (leBytes 2) ++ zeros (2 * (MAX_KEYS - r.schemes.length)))) ++
      leBytes 8 r.deposit) ++ leBytes 8 r.registeredSlot).length = 112 := by
    have hmk : MAX_KEYS = 8 := rfl
    have hlen := (validateSchemes_length h.2.2.1).2
    simp [DISC, zeros, h.1, h.2.1, hfm, leBytes_length]
    omega
  rw [encode_eq112, show (112 : Nat) =
      ((((DISC ++ [VERSION, UInt8.ofNat r.schemes.length] ++ zeros 6 ++
        r.authority ++ r.commitment) ++
        (r.schemes.flatMap (leBytes 2) ++ zeros (2 * (MAX_KEYS - r.schemes.length)))) ++
        leBytes 8 r.deposit) ++ leBytes 8 r.registeredSlot).length + 0
      by omega,
    slice_append_add]
  unfold slice
  rw [List.drop_zero, List.take_of_length_le (by simp [leBytes_length])]

theorem slice_encode_padding {r : Record} (h : r.WF) :
    slice (encode r) (80 + 2 * r.schemes.length) (16 - 2 * r.schemes.length) =
      zeros (2 * (MAX_KEYS - r.schemes.length)) := by
  have hfm : (r.schemes.flatMap (leBytes 2)).length = 2 * r.schemes.length :=
    flatMap_leBytes_length _
  have hmk : MAX_KEYS = 8 := rfl
  have hlen := (validateSchemes_length h.2.2.1).2
  have hP : ((DISC ++ [VERSION, UInt8.ofNat r.schemes.length] ++ zeros 6 ++
      r.authority ++ r.commitment) ++ r.schemes.flatMap (leBytes 2)).length =
      80 + 2 * r.schemes.length := by
    simp [DISC, zeros, h.1, h.2.1, hfm]
    omega
  rw [encode_eqpad, show 80 + 2 * r.schemes.length =
      ((DISC ++ [VERSION, UInt8.ofNat r.schemes.length] ++ zeros 6 ++
        r.authority ++ r.commitment) ++ r.schemes.flatMap (leBytes 2)).length + 0
      by omega,
    slice_append_add,
    show 16 - 2 * r.schemes.length = 2 * (MAX_KEYS - r.schemes.length) by omega]
  have h := take_slice_zero (zeros (2 * (MAX_KEYS - r.schemes.length)))
    (leBytes 8 r.deposit ++ (leBytes 8 r.registeredSlot ++ leBytes 8 r.updatedSlot))
  rwa [show (zeros (2 * (MAX_KEYS - r.schemes.length))).length =
      2 * (MAX_KEYS - r.schemes.length) by simp [zeros]] at h

/-- Round trip: decoding the packed bytes of a well-formed record gives the
record back (`RegistryRecord::unpack(pack(r)) == r`). -/
theorem decode_encode {r : Record} (h : r.WF) : decode (encode r) = some r := by
  obtain ⟨ha, hc, hs, hlt, hdep, hreg, hupd⟩ := h
  have hlen := validateSchemes_length hs
  have hmk : MAX_KEYS = 8 := rfl
  have h9 : (encode r)[9]!.toNat = r.schemes.length := by
    rw [getElem9_encode, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have h256 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  have hdep' : r.deposit < 256 ^ 8 := by rw [h256]; exact hdep
  have hreg' : r.registeredSlot < 256 ^ 8 := by rw [h256]; exact hreg
  have hupd' : r.updatedSlot < 256 ^ 8 := by rw [h256]; exact hupd
  unfold decode
  split
  · exfalso
    rename_i hcon
    rw [encode_length ⟨ha, hc, hs, hlt, hdep, hreg, hupd⟩] at hcon
    exact hcon rfl
  split
  · exfalso
    rename_i hcon
    rw [slice_encode_head] at hcon
    exact hcon rfl
  split
  · exfalso
    rename_i hcon
    rw [getElem8_encode] at hcon
    exact hcon rfl
  split
  · exfalso
    rename_i hcon
    rw [slice_encode_zeros6] at hcon
    exact absurd hcon (by decide)
  dsimp only
  split
  · exfalso
    rename_i hcon
    rw [h9] at hcon
    omega
  split
  · exfalso
    rename_i hcon
    rw [h9, slice_encode_padding ⟨ha, hc, hs, hlt, hdep, hreg, hupd⟩] at hcon
    exact absurd hcon (by simp [zeros])
  split
  · exfalso
    rename_i hcon
    rw [h9, decode_schemes_map ⟨ha, hc, hs, hlt, hdep, hreg, hupd⟩, hs] at hcon
    exact absurd hcon (by decide)
  rw [h9, slice_encode_authority ⟨ha, hc, hs, hlt, hdep, hreg, hupd⟩,
    slice_encode_commitment ⟨ha, hc, hs, hlt, hdep, hreg, hupd⟩,
    decode_schemes_map ⟨ha, hc, hs, hlt, hdep, hreg, hupd⟩,
    slice_encode_deposit ⟨ha, hc, hs, hlt, hdep, hreg, hupd⟩,
    slice_encode_reg ⟨ha, hc, hs, hlt, hdep, hreg, hupd⟩,
    slice_encode_upd ⟨ha, hc, hs, hlt, hdep, hreg, hupd⟩,
    readLe_leBytes 8 r.deposit hdep', readLe_leBytes 8 r.registeredSlot hreg',
    readLe_leBytes 8 r.updatedSlot hupd']

theorem leBytes_readLe : ∀ x : Bytes, leBytes x.length (readLe x) = x := by
  intro x
  induction x with
  | nil => rfl
  | cons b t ih =>
    rw [List.length_cons, leBytes_succ]
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    have hmod : (b.toNat + 256 * readLe t) % 256 = b.toNat := by omega
    have hdiv : (b.toNat + 256 * readLe t) / 256 = readLe t := by omega
    show UInt8.ofNat ((b.toNat + 256 * readLe t) % 256) ::
        leBytes t.length ((b.toNat + 256 * readLe t) / 256) = b :: t
    rw [hmod, hdiv, ih, UInt8.ofNat_toNat]

theorem slice_add (b : Bytes) (o m n : Nat) :
    slice b o (m + n) = slice b o m ++ slice b (o + m) n := by
  unfold slice
  rw [List.take_add, List.drop_drop]

theorem slice_two (b : Bytes) (o : Nat) (h : o + 2 ≤ b.length) :
    slice b o 2 = [b[o]!, b[o + 1]!] := by
  have hlen : 2 ≤ (b.drop o).length := by rw [List.length_drop]; omega
  obtain ⟨x, t, ht⟩ : ∃ x t, b.drop o = x :: t := by
    cases hd : b.drop o with
    | nil => simp [hd] at hlen
    | cons x t => exact ⟨x, t, rfl⟩
  obtain ⟨y, t', ht'⟩ : ∃ y t', t = y :: t' := by
    cases hd : t with
    | nil => rw [ht, hd] at hlen; simp at hlen
    | cons y t' => exact ⟨y, t', rfl⟩
  have hx : b[o]! = x := by
    have h1 : b[o]? = some x := by
      have h2 := List.getElem?_drop (xs := b) (i := o) (j := 0)
      rw [ht] at h2
      simpa using h2.symm
    rw [List.getElem!_eq_getElem?_getD, h1]; rfl
  have hy : b[o + 1]! = y := by
    have h1 : b[o + 1]? = some y := by
      have h2 := List.getElem?_drop (xs := b) (i := o) (j := 1)
      rw [ht, ht'] at h2
      simpa using h2.symm
    rw [List.getElem!_eq_getElem?_getD, h1]; rfl
  unfold slice
  rw [ht, ht']
  show [x, y] = [b[o]!, b[o + 1]!]
  rw [hx, hy]

theorem any_zero (l : Bytes) (h : l.any (· ≠ 0) = false) : l = zeros l.length := by
  have hmem : ∀ x ∈ l, x = 0 := by
    intro x hx
    have h2 := List.any_eq_false.mp h x hx
    simp only [Bool.not_eq_true] at h2
    by_cases hx0 : x = 0
    · exact hx0
    · exact absurd hx0 (of_decide_eq_false h2)
  exact List.eq_replicate_of_mem hmem

theorem append_slices (b : Bytes) (h : b.length = 120) :
    b = slice b 0 8 ++ (slice b 8 2 ++ (slice b 10 6 ++ (slice b 16 32 ++
      (slice b 48 32 ++ (slice b 80 16 ++ (slice b 96 8 ++
      (slice b 104 8 ++ slice b 112 8))))))) := by
  have htail : (b.drop 96).take 24 =
      (b.drop 96).take 8 ++ ((b.drop 104).take 8 ++ (b.drop 112).take 8) := by
    rw [show (24 : Nat) = 8 + 16 from rfl, List.take_add,
      show (16 : Nat) = 8 + 8 from rfl, List.take_add, List.drop_drop, List.drop_drop,
      show (96 + 8 : Nat) = 104 from rfl, show (104 + 8 : Nat) = 112 from rfl]
  have key : b.take 120 = slice b 0 8 ++ (slice b 8 2 ++ (slice b 10 6 ++ (slice b 16 32 ++
      (slice b 48 32 ++ (slice b 80 16 ++ (slice b 96 8 ++
      (slice b 104 8 ++ slice b 112 8))))))) := by
    rw [show (120 : Nat) = 8 + 112 from rfl, List.take_add,
      show (112 : Nat) = 2 + 110 from rfl, List.take_add, List.drop_drop,
      show (8 + 2 : Nat) = 10 from rfl,
      show (110 : Nat) = 6 + 104 from rfl, List.take_add, List.drop_drop,
      show (10 + 6 : Nat) = 16 from rfl,
      show (104 : Nat) = 32 + 72 from rfl, List.take_add, List.drop_drop,
      show (16 + 32 : Nat) = 48 from rfl,
      show (72 : Nat) = 32 + 40 from rfl, List.take_add, List.drop_drop,
      show (48 + 32 : Nat) = 80 from rfl,
      show (40 : Nat) = 16 + 24 from rfl, List.take_add, List.drop_drop,
      show (80 + 16 : Nat) = 96 from rfl,
      htail]
    rfl
  rwa [List.take_of_length_le (show b.length ≤ 120 by omega)] at key


/-- Canonical encoding: `unpack` accepts only the bytes `pack` produces, so
there is exactly one byte string per record (reserved/padding bytes are
zero, no trailing data). -/
theorem encode_decode {b : Bytes} {r : Record} (h : decode b = some r) : encode r = b := by
  have hb : b.length = RECORD_LEN := decode_length h
  simp only [RECORD_LEN] at hb
  have hmk : MAX_KEYS = 8 := rfl
  unfold decode at h
  split at h <;> try contradiction
  by_cases hD : slice b 0 8 ≠ DISC
  · rw [if_pos hD] at h; contradiction
  rw [if_neg hD] at h
  have hDeq : slice b 0 8 = DISC := by
    by_cases h' : slice b 0 8 = DISC
    · exact h'
    · exact absurd h' hD
  by_cases h8 : b[8]! ≠ VERSION
  · rw [if_pos h8] at h; contradiction
  rw [if_neg h8] at h
  have h8eq : b[8]! = VERSION := by
    by_cases h' : b[8]! = VERSION
    · exact h'
    · exact absurd h' h8
  by_cases hn : b[9]!.toNat = 0 ∨ b[9]!.toNat > MAX_KEYS
  · rw [if_pos hn] at h; contradiction
  rw [if_neg hn] at h
  by_cases hres : (slice b 10 6).any (· ≠ 0) = true
  · rw [if_pos hres] at h; contradiction
  rw [if_neg hres] at h
  by_cases hpad : (slice b (80 + 2 * b[9]!.toNat) (16 - 2 * b[9]!.toNat)).any (· ≠ 0) = true
  · rw [if_pos hpad] at h; contradiction
  rw [if_neg hpad] at h
  by_cases hvs : validSchemes (List.map (fun i => readLe (slice b (80 + 2 * i) 2)) (List.range b[9]!.toNat)) = false
  · rw [if_pos hvs] at h; contradiction
  rw [if_neg hvs] at h
  injection h with h'
  subst h'
  have hn8 : b[9]!.toNat ≤ 8 := by omega
  have h10 : slice b 10 6 = zeros 6 := by
    have h1 := any_zero _ (by simpa using hres)
    rwa [slice_length, show min 6 (b.length - 10) = 6 by omega] at h1
  have hpad'' : slice b (80 + 2 * b[9]!.toNat) (16 - 2 * b[9]!.toNat) =
      zeros (2 * (MAX_KEYS - b[9]!.toNat)) := by
    have h1 : slice b (80 + 2 * b[9]!.toNat) (16 - 2 * b[9]!.toNat) =
        zeros (slice b (80 + 2 * b[9]!.toNat) (16 - 2 * b[9]!.toNat)).length :=
      any_zero _ (by simpa using hpad)
    rw [slice_length] at h1
    rwa [show min (16 - 2 * b[9]!.toNat) (b.length - (80 + 2 * b[9]!.toNat)) =
      2 * (MAX_KEYS - b[9]!.toNat) by omega] at h1
  have h89 : slice b 8 2 = [VERSION, b[9]!] := by
    rw [slice_two b 8 (by omega)]
    show [b[8]!, b[9]!] = [VERSION, b[9]!]
    rw [h8eq]
  have hfm' : ∀ n : Nat, n ≤ 8 →
      (List.map (fun i => readLe (slice b (80 + 2 * i) 2)) (List.range n)).flatMap (leBytes 2) =
        slice b 80 (2 * n) := by
    intro n hn8'
    induction n with
    | zero => rfl
    | succ n ih =>
      have ih' := ih (by omega)
      rw [List.range_succ, List.map_append, List.flatMap_append, ih']
      simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hw : (slice b (80 + 2 * n) 2).length = 2 := by
        rw [slice_length]; omega
      have hpt : leBytes 2 (readLe (slice b (80 + 2 * n) 2)) = slice b (80 + 2 * n) 2 := by
        have h := leBytes_readLe (slice b (80 + 2 * n) 2)
        rwa [hw] at h
      rw [hpt, show 2 * (n + 1) = 2 * n + 2 by omega, slice_add]
  have h80 : ∀ pre : Bytes, (pre ++ (List.map (fun i => readLe (slice b (80 + 2 * i) 2)) (List.range (b[9]!.toNat))).flatMap (leBytes 2)) ++
      zeros (2 * (MAX_KEYS - (List.map (fun i => readLe (slice b (80 + 2 * i) 2)) (List.range (b[9]!.toNat))).length)) =
      pre ++ slice b 80 16 := by
    intro pre
    rw [List.length_map, List.length_range, hfm' _ hn8, ← hpad'', List.append_assoc,
      ← slice_add, show 2 * b[9]!.toNat + (16 - 2 * b[9]!.toNat) = 16 by omega]
  have h96 : leBytes 8 (readLe (slice b 96 8)) = slice b 96 8 := by
    have hw : (slice b 96 8).length = 8 := by rw [slice_length]; omega
    have h := leBytes_readLe (slice b 96 8)
    rwa [hw] at h
  have h104 : leBytes 8 (readLe (slice b 104 8)) = slice b 104 8 := by
    have hw : (slice b 104 8).length = 8 := by rw [slice_length]; omega
    have h := leBytes_readLe (slice b 104 8)
    rwa [hw] at h
  have h112 : leBytes 8 (readLe (slice b 112 8)) = slice b 112 8 := by
    have hw : (slice b 112 8).length = 8 := by rw [slice_length]; omega
    have h := leBytes_readLe (slice b 112 8)
    rwa [hw] at h
  refine Eq.trans ?_ (append_slices b hb).symm
  unfold encode
  dsimp only
  rw [h80, h96, h104, h112, hDeq, h89, h10, List.length_map, List.length_range, UInt8.ofNat_toNat]
  simp only [List.append_assoc]


/-- Decoded records are well formed. -/
theorem decode_wf {b : Bytes} {r : Record} (h : decode b = some r) : r.WF := by
  have hb : b.length = RECORD_LEN := decode_length h
  simp only [RECORD_LEN] at hb
  unfold decode at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  by_cases hn : b[9]!.toNat = 0 ∨ b[9]!.toNat > MAX_KEYS
  · rw [if_pos hn] at h; contradiction
  rw [if_neg hn] at h
  repeat' split at h
  all_goals try contradiction
  by_cases hvs : validSchemes (List.map (fun i => readLe (slice b (80 + 2 * i) 2)) (List.range b[9]!.toNat)) = false
  · rw [if_pos hvs] at h; contradiction
  rw [if_neg hvs] at h
  injection h with h'
  subst h'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [slice_length]; omega
  · rw [slice_length]; omega
  · simpa using hvs
  · intro s hs
    simp only [List.mem_map, List.mem_range] at hs
    obtain ⟨i, _, rfl⟩ := hs
    have hlt := readLe_slice_lt b (80 + 2 * i) 2
    have h216 : (256 : Nat) ^ 2 = 2 ^ 16 := by decide
    omega
  · have hlt := readLe_slice_lt b 96 8
    have h264 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
    omega
  · have hlt := readLe_slice_lt b 104 8
    have h264 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
    omega
  · have hlt := readLe_slice_lt b 112 8
    have h264 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
    omega

/-- Instruction round trip (`RegistryInstruction::unpack(pack(ix)) == ix`)
for 32-byte commitments and 16-bit scheme ids. -/
theorem unpack_pack {ix : Ix} {d : Bytes} (h : ix.pack = .ok d)
    (hc : ∀ c s, (ix = .register c s ∨ ix = .replace c s) →
      c.length = 32 ∧ ∀ x ∈ s, x < 2 ^ 16) :
    unpack d = .ok ix := by
  have hmk : MAX_KEYS = 8 := rfl
  cases ix with
  | remove =>
    have h' : Except.ok [TAG_REMOVE] = Except.ok d := h
    injection h' with h''
    subst h''
    rfl
  | register c s =>
    have hcs := hc c s (Or.inl rfl)
    have hv : validateSchemes s = .ok () := by
      cases hvs : validateSchemes s with
      | error e =>
        exfalso
        have hcontra : Ix.pack (.register c s) = .error e := by
          show (match validateSchemes s with
            | .error e' => Except.error e'
            | .ok () => Except.ok ([TAG_REGISTER] ++ c ++ [UInt8.ofNat s.length] ++
                s.flatMap (leBytes 2))) = _
          rw [hvs]
        rw [hcontra] at h
        cases h
      | ok u =>
        cases u
        rfl
    have hn8 : s.length ≤ MAX_KEYS := by
      by_cases hcon : s.length ≤ MAX_KEYS
      · exact hcon
      · exfalso
        have hgt : MAX_KEYS < s.length := Nat.not_le.mp hcon
        have hne : s.isEmpty = false := by
          cases s with
          | nil => simp at hgt
          | cons x t => rfl
        unfold validateSchemes at hv
        rw [if_neg (by simp [hne] : ¬ (s.isEmpty = true)), if_pos hgt] at hv
        cases hv
    have hpack : Ix.pack (.register c s) =
        .ok ([TAG_REGISTER] ++ c ++ [UInt8.ofNat s.length] ++ s.flatMap (leBytes 2)) := by
      show (match validateSchemes s with
        | .error e' => Except.error e'
        | .ok () => Except.ok ([TAG_REGISTER] ++ c ++ [UInt8.ofNat s.length] ++
            s.flatMap (leBytes 2))) = _
      rw [hv]
    rw [hpack] at h
    injection h with h'
    subst h'
    show unpack (TAG_REGISTER :: ((c ++ [UInt8.ofNat s.length]) ++ s.flatMap (leBytes 2))) =
      .ok (.register c s)
    have htake : ((c ++ [UInt8.ofNat s.length]) ++ s.flatMap (leBytes 2)).take 32 = c := by
      simp [hcs.1, List.take_append]
    have hdrop : ((c ++ [UInt8.ofNat s.length]) ++ s.flatMap (leBytes 2)).drop 33 =
        s.flatMap (leBytes 2) := by
      simp [hcs.1, List.drop_append]
    have hidx : ((c ++ [UInt8.ofNat s.length]) ++ s.flatMap (leBytes 2))[32]! =
        UInt8.ofNat s.length := by
      simp [hcs.1]
    have hn' : (((c ++ [UInt8.ofNat s.length]) ++ s.flatMap (leBytes 2))[32]!).toNat =
        s.length := by
      rw [hidx, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hids : (((c ++ [UInt8.ofNat s.length]) ++ s.flatMap (leBytes 2)).drop 33).length =
        2 * (((c ++ [UInt8.ofNat s.length]) ++ s.flatMap (leBytes 2))[32]!).toNat := by
      rw [hdrop, hn', flatMap_leBytes_length]
    have hlen33 : ¬ (((c ++ [UInt8.ofNat s.length]) ++ s.flatMap (leBytes 2)).length < 33) := by
      have e1 : ((c ++ [UInt8.ofNat s.length]) ++ s.flatMap (leBytes 2)).length =
          (c.length + 1) + 2 * s.length := by
        rw [List.length_append, List.length_append, List.length_cons, List.length_nil,
          flatMap_leBytes_length]
      omega
    have hmap : (List.range (((c ++ [UInt8.ofNat s.length]) ++ s.flatMap (leBytes 2))[32]!).toNat).map
        (fun i => readLe (List.take 2 (List.drop (2 * i)
          (List.drop 33 ((c ++ [UInt8.ofNat s.length]) ++ s.flatMap (leBytes 2)))))) = s := by
      rw [hn', hdrop]
      show (List.range s.length).map (fun i => readLe (slice (s.flatMap (leBytes 2)) (2 * i) 2)) = s
      exact map_range_readLe_flatMap s hcs.2
    unfold unpack
    dsimp only
    rw [if_neg (by decide : ¬ (TAG_REGISTER = TAG_REMOVE)),
      if_pos (Or.inl rfl : TAG_REGISTER = TAG_REGISTER ∨ TAG_REGISTER = TAG_REPLACE),
      if_neg hlen33]
    rw [if_neg (not_not_intro hids)]
    rw [hmap, hv, htake, if_pos rfl]
  | replace c s =>
    have hcs := hc c s (Or.inr rfl)
    have hv : validateSchemes s = .ok () := by
      cases hvs : validateSchemes s with
      | error e =>
        exfalso
        have hcontra : Ix.pack (.replace c s) = .error e := by
          show (match validateSchemes s with
            | .error e' => Except.error e'
            | .ok () => Except.ok ([TAG_REPLACE] ++ c ++ [UInt8.ofNat s.length] ++
                s.flatMap (leBytes 2))) = _
          rw [hvs]
        rw [hcontra] at h
        cases h
      | ok u =>
        cases u
        rfl
    have hn8 : s.length ≤ MAX_KEYS := by
      by_cases hcon : s.length ≤ MAX_KEYS
      · exact hcon
      · exfalso
        have hgt : MAX_KEYS < s.length := Nat.not_le.mp hcon
        have hne : s.isEmpty = false := by
          cases s with
          | nil => simp at hgt
          | cons x t => rfl
        unfold validateSchemes at hv
        rw [if_neg (by simp [hne] : ¬ (s.isEmpty = true)), if_pos hgt] at hv
        cases hv
    have hpack : Ix.pack (.replace c s) =
        .ok ([TAG_REPLACE] ++ c ++ [UInt8.ofNat s.length] ++ s.flatMap (leBytes 2)) := by
      show (match validateSchemes s with
        | .error e' => Except.error e'
        | .ok () => Except.ok ([TAG_REPLACE] ++ c ++ [UInt8.ofNat s.length] ++
            s.flatMap (leBytes 2))) = _
      rw [hv]
    rw [hpack] at h
    injection h with h'
    subst h'
    show unpack (TAG_REPLACE :: ((c ++ [UInt8.ofNat s.length]) ++ s.flatMap (leBytes 2))) =
      .ok (.replace c s)
    have htake : ((c ++ [UInt8.ofNat s.length]) ++ s.flatMap (leBytes 2)).take 32 = c := by
      simp [hcs.1, List.take_append]
    have hdrop : ((c ++ [UInt8.ofNat s.length]) ++ s.flatMap (leBytes 2)).drop 33 =
        s.flatMap (leBytes 2) := by
      simp [hcs.1, List.drop_append]
    have hidx : ((c ++ [UInt8.ofNat s.length]) ++ s.flatMap (leBytes 2))[32]! =
        UInt8.ofNat s.length := by
      simp [hcs.1]
    have hn' : (((c ++ [UInt8.ofNat s.length]) ++ s.flatMap (leBytes 2))[32]!).toNat =
        s.length := by
      rw [hidx, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hids : (((c ++ [UInt8.ofNat s.length]) ++ s.flatMap (leBytes 2)).drop 33).length =
        2 * (((c ++ [UInt8.ofNat s.length]) ++ s.flatMap (leBytes 2))[32]!).toNat := by
      rw [hdrop, hn', flatMap_leBytes_length]
    have hlen33 : ¬ (((c ++ [UInt8.ofNat s.length]) ++ s.flatMap (leBytes 2)).length < 33) := by
      have e1 : ((c ++ [UInt8.ofNat s.length]) ++ s.flatMap (leBytes 2)).length =
          (c.length + 1) + 2 * s.length := by
        rw [List.length_append, List.length_append, List.length_cons, List.length_nil,
          flatMap_leBytes_length]
      omega
    have hmap : (List.range (((c ++ [UInt8.ofNat s.length]) ++ s.flatMap (leBytes 2))[32]!).toNat).map
        (fun i => readLe (List.take 2 (List.drop (2 * i)
          (List.drop 33 ((c ++ [UInt8.ofNat s.length]) ++ s.flatMap (leBytes 2)))))) = s := by
      rw [hn', hdrop]
      show (List.range s.length).map (fun i => readLe (slice (s.flatMap (leBytes 2)) (2 * i) 2)) = s
      exact map_range_readLe_flatMap s hcs.2
    unfold unpack
    dsimp only
    rw [if_neg (by decide : ¬ (TAG_REPLACE = TAG_REMOVE)),
      if_pos (Or.inr rfl : TAG_REPLACE = TAG_REGISTER ∨ TAG_REPLACE = TAG_REPLACE),
      if_neg hlen33]
    rw [if_neg (not_not_intro hids)]
    rw [hmap, hv, htake, if_neg (by decide : ¬ (TAG_REPLACE = TAG_REGISTER))]


end PqRegistry
