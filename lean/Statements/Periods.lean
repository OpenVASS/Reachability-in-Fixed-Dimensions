import Statements.Multiple

/-! A walk through a fixed base with inserted powers. A period
repeated more than once must agree with the sign of the prescribed
displacement in every coordinate. The cost counts each period once
and one unit per insertion, even for an empty word. -/

namespace VASS.Ordinary.Raw.Plane

variable {d : ℕ}

inductive Schedule (G : List (Arc d)) (y : Row d) :
    ℕ → List (Arc d) → ℕ → List (Arc d) → ℕ → Prop
  | nil (p) : Schedule G y p [] p [] 0
  | edge {e a q w k} : e ∈ G → Schedule G y e.dst a q w k →
      Schedule G y e.src (e :: a) q (e :: w) (1+k)
  | loop {p a q w k c n} : Walk G p c p → (n = 1 ∨ Linear.Aligned y (effect c)) →
      Schedule G y p a q w k → Schedule G y p a q (copies c n ++ w) (c.length+1+k)

def PlanarSchedule : Prop :=
  ∃ b, ∀ {d : ℕ} (G w : List (Arc d)) (p L : ℕ),
    d ≤ L → G.length ≤ L → BoundUpdates G L → cycleRank G ≤ 2 → Walk G p w p →
    ∃ a u k, k ≤ elementary b L ∧ w ⊆ a ∧
      Schedule G (effect w) p a p u k ∧ effect u = effect w

end VASS.Ordinary.Raw.Plane
