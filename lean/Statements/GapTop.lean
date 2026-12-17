import Statements.GapPorts
import Statements.Single

/-! A local gap result through rank three would remove another
level from both the general and strongly connected bounds. -/

namespace VASS.Ordinary

def topIndex (k r : ℕ) := baseIndex k (r-1)

def TopRankWitness (k : ℕ) : Prop :=
  ∃ c, ∀ {d : ℕ} (A : Instance d) (r : ℕ), TopSlot A r → Reachable A →
    Short A (cutoff (topIndex k r) c A.size)

def TopRankSearch (k : ℕ) : Prop :=
  ∃ c b, ∀ {d : ℕ} (A : Instance d) (r : ℕ), r ≤ d → TopSlot A r →
    let z := A.decideWith (topIndex k r) c
    (z.yes = true ↔ Reachable A) ∧ z.work ≤ cutoff (topIndex k r) b A.size

def GapTop : Prop :=
  ∀ k, Raw.Chain.GapPorts k → TopRankWitness k ∧ TopRankSearch k ∧
    WitnessBound connected (topIndex k) ∧ SearchBound connected (topIndex k)

def RankThreeConsequences : Prop :=
  Raw.Chain.GapPorts 3 →
    WitnessBound general (fun d => max 2 (d-1)) ∧ SearchBound general (fun d => max 2 (d-1)) ∧
    WitnessBound connected (fun d => max 2 (d-2)) ∧ SearchBound connected (fun d => max 2 (d-2))

end VASS.Ordinary
