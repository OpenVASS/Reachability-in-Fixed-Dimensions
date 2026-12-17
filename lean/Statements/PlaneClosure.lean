import Statements.LevelRoute

/-! Uniform closure for chains whose visits have a prescribed
level of a common plane with all physical sites available. -/

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping

def PlaneClosure : Prop :=
  ∃ c t, ∀ m, 2 ≤ m → ∀ {d L : ℕ} {s : Chain d} {H : Space d},
    dimension H = 2*m+2 → (∃ z ∈ H, Available Finset.univ z) →
    s.Problem L → OnPlane H L s → s.Closed (cutoff (m+1) c (max L t))

end VASS.Ordinary.Raw.Terminal
