import Statements.NestedWindows
import Statements.RankDefect

/-! A residual scan needs its final sites only when all lower
calls have agreed on the heights. Its error is fixed immediately. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d : ℕ}

def NestedReply (G : List (Arc d)) (J : Finset (Fin d)) (C : Chunk d)
    (n L r s h U c g : ℕ) :=
  ∀ (R : ℕ → ℕ) (p q z : ℕ), Monotone R → s ≤ R p → R q ≤ h →
    let K := elementary g n + 1
    p + Scan.width d (K+z) ≤ q →
    ∃ x y, WindowLeft d p q z x y ∧
      let M := selectionCost c r K (L+R x)
      NestedWindows d c (r-1) (M*M) M (R y)
        (Reply G J C (selectionCost c r K (L+s+U)))

def NestedRequests (r b c g : ℕ) :=
  ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
      (C : Chunk d) (n L s h U : ℕ),
    d ≤ n → d ≤ L → G.length ≤ L → BoundUpdates G L → cycleSpace G ≤ H →
    Supported J H → Responsive J H → elementary b (L+s) < h →
    Origin G H J C n L r (elementary b (L+s)) → HardPiece G H J C n L r s h U →
    NestedReply G J C n L r s h U c g

/-- The bottom pair in the induction above the rank-five base. -/
def ThreeRequests : Prop := ∀ b, ∃ c g, NestedRequests 3 b c g

def FurtherRequests : Prop := ∀ b, ∃ c g, ∀ r, 4 ≤ r → NestedRequests r b c g

def AllRequests : Prop := ∀ b, ∃ c g, ∀ r, 3 ≤ r → NestedRequests r b c g

end VASS.Ordinary.Raw.Terminal.Outer
