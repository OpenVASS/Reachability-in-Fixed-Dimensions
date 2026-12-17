import Statements.RankTwoHeight

/-!
Height before the first strict cover in a peak part. Projection is
onto precisely the waiting coordinates. Equal returns are allowed.
The same constant works for all ranks, graphs and dimensions.
-/

namespace VASS.Ordinary.Raw.Terminal

open Travel

def SelectionRank : Prop :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (W : Finset (Fin d)) (p q : ℕ)
    (x : Row d) (w : List (Arc d)) (L V r X : ℕ),
    G.length ≤ L → BoundUpdates G V → 2 ≤ r →
    d ≤ X → L+1 ≤ X → V ≤ X → L*V ≤ X → c ≤ X →
    Walk G p w q → Legal W x w → (∀ i ∈ W, x i ≤ X) → ¬StrictCover G W p w →
    (rankOn (cycleSpace G) W ≤ r → Travel.Below W x w ((F r)^[c] X)) ∧
    (rankOn (cycleSpace G) W ≤ r+1 → Travel.Below W x w ((F r)^[c*(L+1)] X))

end VASS.Ordinary.Raw.Terminal
