import Lean
namespace BunkerDaily
def prior (spent last now : Nat) : Nat :=
  if now / 86400 = last / 86400 then spent else 0

def debit (limit spent last amount now : Nat) : Option Nat :=
  if now < last ∨ amount = 0 ∨ limit = 0 ∨ spent > limit then none
  else if amount > limit - prior spent last now then none
  else some (prior spent last now + amount)

theorem prior_le {spent last now : Nat} : prior spent last now ≤ spent := by
  unfold prior
  split <;> omega

theorem successful_cap {limit spent last amount now next : Nat}
    (h : debit limit spent last amount now = some next) : next ≤ limit := by
  unfold debit at h
  split at h
  · contradiction
  · rename_i valid
    split at h
    · contradiction
    · rename_i fits
      have hp : prior spent last now ≤ spent := prior_le
      have hs : spent ≤ limit := by omega
      have he : prior spent last now + amount = next := Option.some.inj h
      omega

theorem clock_regression {limit spent last amount now : Nat} (h : now < last) :
    debit limit spent last amount now = none := by
  simp [debit, h]

theorem zero_rejected {limit spent last now : Nat} :
    debit limit spent last 0 now = none := by simp [debit]

theorem same_day_add {limit spent last amount now next : Nat}
    (day : now / 86400 = last / 86400)
    (h : debit limit spent last amount now = some next) :
    next = spent + amount := by
  unfold debit at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · simpa [prior, day] using (Option.some.inj h).symm

theorem new_day_add {limit spent last amount now next : Nat}
    (day : now / 86400 ≠ last / 86400)
    (h : debit limit spent last amount now = some next) :
    next = amount := by
  unfold debit at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · simpa [prior, day] using (Option.some.inj h).symm

end BunkerDaily

def main : IO Unit := do
  let contents ← IO.FS.readFile "bunker/formal/daily-vectors.txt"
  let mut count := 0
  for line in contents.splitOn "\n" do
    if line.isEmpty then continue
    let parsed := (line.splitOn " ").map String.toNat?
    match parsed with
    | [some limit,some spent,some last,some amount,some now,some ok,some next] =>
      let expected := if ok == 1 then some next else none
      if BunkerDaily.debit limit spent last amount now != expected then
        throw (IO.userError ("mismatch: " ++ line))
      count := count + 1
    | _ => throw (IO.userError ("bad vector: " ++ line))
  if count == 0 then throw (IO.userError "no vectors")
  IO.println s!"Lean daily vectors passed: {count}"

#print axioms BunkerDaily.successful_cap
#print axioms BunkerDaily.same_day_add
#print axioms BunkerDaily.new_day_add
