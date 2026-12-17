import Statements.Compact
import Statements.DeepLoops
import Statements.FewPeriods

/-! The deep case of the planar component argument with arbitrary
end controls. The dimension and the logarithm of the stored graph
size are bounded by B. -/

namespace VASS.Ordinary.Raw.Plane

def DeepPath : Prop :=
  ∃ c, ∀ {d : ℕ} (G w : List (Arc d)) (x y : Config d) (B R : ℕ),
    6 ≤ B → d ≤ B → G.length ≤ 2^B → BoundUpdates G (2^B) →
    cycleRank G ≤ 2 → Run G x w y → ReachControl G y.pc x.pc → Floors G x →
    Deep G (2^(B^c)) x → Deep G (2^(B^c)) y → Compact G x y (B^c) R

end VASS.Ordinary.Raw.Plane
