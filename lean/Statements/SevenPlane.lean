import Statements.LevelRoute

namespace VASS.Ordinary.Raw.Terminal

open Linear.Grouping Linear.Ordered

def SevenPlane : Prop :=
  ∃ c, ∀ {L : ℕ} {s : Chain 7} {H : Space 7},
    dimension H = 6 → (∃ z ∈ H, Available Finset.univ z) →
    s.Problem L → OnPlane H L s → s.Closed (cutoff 3 c L)

end VASS.Ordinary.Raw.Terminal
