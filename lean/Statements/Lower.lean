import Statements.Reduction

namespace VASS

/-- Floor division, ordinary physical dimension, and exact zero endpoints. -/
def LowerBound : Prop := ∀ d : ℕ, 6 ≤ d → Hard (d / 2) d

end VASS
