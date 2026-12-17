import Statements.DeepPath

/-! A strict cycle price suffices for the shallow argument in the
stored planar graph. The price is allowed to vanish on zero-effect
cycles. No assumption is made on the individual edge charges. -/

namespace VASS.Ordinary.Raw.Plane

variable {d : ℕ}

def Pointed (G : List (Arc d)) (L : ℕ) :=
  ∃ f : Row d, (∀ i, (f i).natAbs ≤ L) ∧
    ∀ p w, Walk G p w p → 0 ≤ cost f w ∧
      ∀ i, ((effect w i).natAbs : ℤ) ≤ (L : ℤ) * cost f w

def PointedShallow : Prop :=
  ∃ c, ∀ {d : ℕ} (G w : List (Arc d)) (x y : Config d) (B R : ℕ),
    6 ≤ B → d ≤ B → G.length ≤ 2^B → BoundUpdates G (2^B) →
    cycleRank G ≤ 2 → Pointed G (2^B) →
    Run G x w y → ReachControl G y.pc x.pc → Shallow G (2^B) x w → Compact G x y (B^c) R

def PointedPlane : Prop :=
  ∃ c, ∀ {d : ℕ} (G w : List (Arc d)) (x y : Config d) (B R : ℕ),
    6 ≤ B → d ≤ B → G.length ≤ 2^B → BoundUpdates G (2^B) →
    cycleRank G ≤ 2 → Pointed G (2^B) →
    Run G x w y → ReachControl G y.pc x.pc → Floors G x → Compact G x y (B^c) R

end VASS.Ordinary.Raw.Plane
