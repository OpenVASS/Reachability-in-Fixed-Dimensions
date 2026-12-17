import Statements.ActualLedger

/-! The residual payment problem only concerns the final chunk with a genuine
debit constraint. The selected peaks may depend on the remaining scale interval. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}

def HardPayment (d r : ℕ) : Prop :=
  ∀ b e, ∃ f g, ∀ (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
    (C : Chunk d) (n L P s h U : ℕ) (m : List (Stock d)),
    d ≤ n → P ≤ n → d ≤ L → P ≤ L → G.length ≤ L → cycleSpace G ≤ H →
    Supported J H → Responsive J H → 2 ≤ r →
    Late G H J C P (elementary b (L+s)) r (d+P+1) L s h U →
    let E := elementary e (L+U)
    ActualLedger G H C E m → ¬Ledger.FreeOrder (J \ C.waiting) (opening C E) m →
    ∀ (R : ℕ → ℕ) (p q z : ℕ), Monotone R → s ≤ R p → R q ≤ h →
    let K := elementary g n + 1
    p + Scan.width d (K+z) ≤ q →
    ∃ x y, WindowLeft d p q z x y ∧
      Payment G J C E (selectionCost f r K (L+s+R x)) (R y) m

end VASS.Ordinary.Raw.Terminal.Outer
