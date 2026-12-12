import Lean
/- Abstract policy predicates only; no claim of Rust/SBF correspondence. -/
namespace Bunker
structure Intent where
  destination : Nat
  amount : Nat
  deriving DecidableEq
structure Policy where
  frozen : Bool
  approvals : Nat
  hashApproved : Bool
  nonce : Nat
  epoch : Nat
  eta : Nat
  expiry : Nat
  cap : Nat
  dailyRemaining : Nat
  expected : Intent

def Allowed (p : Policy) (a : Intent) (nonce epoch slot : Nat) : Prop :=
  p.frozen = false ∧ 2 ≤ p.approvals ∧ p.hashApproved = true ∧
  nonce = p.nonce ∧ epoch = p.epoch ∧ p.eta ≤ slot ∧ slot ≤ p.expiry ∧
  a = p.expected ∧ 0 < a.amount ∧ a.amount ≤ p.cap ∧ a.amount ≤ p.dailyRemaining

theorem requires_hybrid {p : Policy} {a : Intent} {n e t : Nat}
    (h : Allowed p a n e t) : 2 ≤ p.approvals ∧ p.hashApproved = true :=
  ⟨h.2.1,h.2.2.1⟩

theorem no_frozen {p : Policy} {a : Intent} {n e t : Nat}
    (h : Allowed p a n e t) : p.frozen = false := h.1

theorem binds_nonce_epoch {p : Policy} {a : Intent} {n e t : Nat}
    (h : Allowed p a n e t) : n = p.nonce ∧ e = p.epoch :=
  ⟨h.2.2.2.1,h.2.2.2.2.1⟩

theorem timelock {p : Policy} {a : Intent} {n e t : Nat}
    (h : Allowed p a n e t) : p.eta ≤ t ∧ t ≤ p.expiry :=
  ⟨h.2.2.2.2.2.1,h.2.2.2.2.2.2.1⟩

theorem exact_action {p : Policy} {a : Intent} {n e t : Nat}
    (h : Allowed p a n e t) : a = p.expected := h.2.2.2.2.2.2.2.1

theorem caps {p : Policy} {a : Intent} {n e t : Nat}
    (h : Allowed p a n e t) : a.amount ≤ p.cap ∧ a.amount ≤ p.dailyRemaining :=
  h.2.2.2.2.2.2.2.2.2

theorem daily_subtraction {remaining amount : Nat} (h : amount ≤ remaining) :
    remaining - amount + amount = remaining := by omega
end Bunker
