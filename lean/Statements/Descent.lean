import Statements.RankStep
import Statements.Search

/-! Unconditional bounds from the descent by individual cycle ranks.
The component cap is a promise for the rank-sensitive bounds.
The width bounds carry no restriction on the input graph. -/

namespace VASS.Ordinary

variable {d : ℕ}

/-- Bound the rank of every strongly connected subgraph, equivalently
the maximum rank of the strongly connected components. -/
def ComponentCap (G : List (Arc d)) (r : ℕ) :=
  ∀ (H : List (Arc d)) (x y : Config d), H ⊆ G →
    (Instance.mk x y H).stronglyConnected → cycleRank H ≤ r

def RankWitness : Prop :=
  ∃ c, ∀ {d : ℕ} (A : Instance d) (r : ℕ), ComponentCap A.graph r → Reachable A →
    Short A (cutoff (r+2) c A.size)

def RankSearch : Prop :=
  ∃ c b, ∀ {d : ℕ} (A : Instance d) (r : ℕ), r ≤ d → ComponentCap A.graph r →
    let z := A.decideWith (r+2) c
    (z.yes = true ↔ Reachable A) ∧ z.work ≤ cutoff (r+2) b A.size

def general (d : ℕ) (_ : Instance d) := True

def directIndex (d : ℕ) := d+2

def DirectWitness := WitnessBound general directIndex
def DirectSearch := SearchBound general directIndex

end VASS.Ordinary
