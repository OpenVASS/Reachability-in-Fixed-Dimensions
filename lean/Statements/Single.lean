import Statements.Planar

/-! One initial strongly connected graph can be treated before the
descent through arbitrary component lists. No condition on the
support of an accepting run is imposed on the input. -/

namespace VASS.Ordinary

def singleIndex (d : ℕ) := max 2 (d-1)

def connected (d : ℕ) (A : Instance d) := A.stronglyConnected

def SingleWitness := WitnessBound connected singleIndex
def SingleSearch := SearchBound connected singleIndex

/-- A sharper promise in terms of a rank cap. Only at the maximum
allowed rank are potential floors on inactive coordinates required. -/
def TopSlot {d : ℕ} (A : Instance d) (r : ℕ) :=
  cycleRank A.graph ≤ r ∧ (cycleRank A.graph = r →
    A.stronglyConnected ∧ ∀ i, (∀ c, SimpleCycle A.graph c → effect c i = 0) →
      Floor A.graph A.source i ∧ Floor (back A.graph) A.target i)

def SingleRankWitness : Prop :=
  ∃ c, ∀ {d : ℕ} (A : Instance d) (r : ℕ), TopSlot A r → Reachable A →
    Short A (cutoff (singleIndex r) c A.size)

def SingleRankSearch : Prop :=
  ∃ c b, ∀ {d : ℕ} (A : Instance d) (r : ℕ), r ≤ d → TopSlot A r →
    let z := A.decideWith (singleIndex r) c
    (z.yes = true ↔ Reachable A) ∧ z.work ≤ cutoff (singleIndex r) b A.size

end VASS.Ordinary
