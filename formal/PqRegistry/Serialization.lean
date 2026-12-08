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

/-- Round trip: decoding the packed bytes of a well-formed record gives the
record back (`RegistryRecord::unpack(pack(r)) == r`). -/
theorem decode_encode {r : Record} (h : r.WF) : decode (encode r) = some r := by
  sorry

/-- Canonical encoding: `unpack` accepts only the bytes `pack` produces, so
there is exactly one byte string per record (reserved/padding bytes are
zero, no trailing data). -/
theorem encode_decode {b : Bytes} {r : Record} (h : decode b = some r) : encode r = b := by
  sorry

/-- Decoded records are well formed. -/
theorem decode_wf {b : Bytes} {r : Record} (h : decode b = some r) : r.WF := by
  sorry

/-- Instruction round trip (`RegistryInstruction::unpack(pack(ix)) == ix`)
for 32-byte commitments and 16-bit scheme ids. -/
theorem unpack_pack {ix : Ix} {d : Bytes} (h : ix.pack = .ok d)
    (hc : ∀ c s, (ix = .register c s ∨ ix = .replace c s) →
      c.length = 32 ∧ ∀ x ∈ s, x < 2 ^ 16) :
    unpack d = .ok ix := by
  sorry

end PqRegistry
