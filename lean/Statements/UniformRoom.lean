import Statements.RoomPayment

/-! The size constants are chosen before the two dimension indices.
This form is needed when the interval reduction covers every even
dimension in one bound. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

def UniformRoom : Prop :=
  ∀ b e, ∃ f g u, ∀ {d r : ℕ} (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
    (C : Chunk d) (n L P s h U : ℕ) (m : List (Stock d)),
    d ≤ n → P ≤ n → d ≤ L → P ≤ L → G.length ≤ L → cycleSpace G ≤ H → SmallSpace H L →
    Supported J H → Responsive J H → 3 ≤ r → s ≤ U →
    Late G H J C P (elementary b (L+s)) r (d+P+1) L s h U →
    ActualLedger G H C (elementary e (L+U)) m →
    ∀ (R : ℕ → ℕ) (p q z : ℕ), Monotone R → s ≤ R p → R q ≤ h →
    let K := elementary g n + 1
    p + Scan.width d (K+z) ≤ q →
    ∃ x y, WindowLeft d p q z x y ∧
      Payment G J C (elementary u (L+U)) (selectionCost f r K (L+s+R x)) (R y) m

end VASS.Ordinary.Raw.Terminal.Outer
