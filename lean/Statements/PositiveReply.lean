import Statements.RankSelection
import Statements.NestedReply

/-! The part of the residual request that has a controlled affine
level and a positive silent vector. On the smaller rank the letters
may be arbitrarily large. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

def PositiveRequests : Prop :=
  ∀ b, ∃ c g, ∀ {d r : ℕ} (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
      (C : Chunk d) (n L s h U : ℕ),
    3 ≤ r → d ≤ n → d ≤ L → G.length ≤ L → BoundUpdates G L → cycleSpace G ≤ H →
    Supported J H → Responsive J H → HardPiece G H J C n L r s h U →
    SmallSpace H (L+L*L) → Level H (L+L*L) C.start.stock →
    (∃ a : Stocking d, Linear.Bounded (elementary b (L+s)) a ∧
      liftMark a ∈ silentSpace H C.waiting ∧ Available (J \ C.waiting) (liftMark a)) →
    (dimension H ≤ 2*r ∨
      (dimension H ≤ 2*r+1 ∧ ∃ P, P ≤ n ∧ P ≤ L ∧ Alphabet G P)) →
    NestedReply G J C n L r s h U c g

end VASS.Ordinary.Raw.Terminal.Outer
