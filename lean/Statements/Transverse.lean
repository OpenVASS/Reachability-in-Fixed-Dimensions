import Statements.Supplied

/-! A mixed guard other than the two work coordinates is supported
in the gain direction or has a large reading. The other possibility
does not vary on the free cycles. -/

namespace VASS.Ordinary.Raw.Reward

variable {d : ℕ}

def ActiveAt (G : List (Arc d)) (π : Price d) (l : Fin d) :=
  BothSigns G l ∨ ∃ p w, Walk (unpaid π G) p w p ∧ effect w l ≠ 0

def TransverseRule : Prop :=
  ∀ {d : ℕ} (J : Journey d) (π : Price d) (i j k l : Fin d) (σ : ℤ)
    (F L : ℕ) (C : Chart d), 0 < F → Sector J π i j k σ F L →
    Distant (unpaid π J.graph) i k σ L → C.Valid J.graph π i k L →
    l ≠ i → l ≠ j → C.direction l = 0 → ActiveAt J.graph π l →
    distance J ≤ max (J.start.stock l) (J.finish.stock l)

end VASS.Ordinary.Raw.Reward
