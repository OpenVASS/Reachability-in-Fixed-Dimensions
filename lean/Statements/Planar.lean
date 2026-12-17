import Statements.Descent

/-! Upper bounds from elementary linear path schemes through cycle
rank two. The unrestricted results use the physical dimension. The
rank-sensitive ones assume a supplied cap on the component ranks. -/

namespace VASS.Ordinary

def planarIndex (d : ℕ) := max 2 d

def PlanarRankWitness : Prop :=
  ∃ c, ∀ {d : ℕ} (A : Instance d) (r : ℕ), ComponentCap A.graph r → Reachable A →
    Short A (cutoff (planarIndex r) c A.size)

def PlanarRankSearch : Prop :=
  ∃ c b, ∀ {d : ℕ} (A : Instance d) (r : ℕ), r ≤ d → ComponentCap A.graph r →
    let z := A.decideWith (planarIndex r) c
    (z.yes = true ↔ Reachable A) ∧ z.work ≤ cutoff (planarIndex r) b A.size

def PlanarWitness := WitnessBound general planarIndex
def PlanarSearch := SearchBound general planarIndex

end VASS.Ordinary
