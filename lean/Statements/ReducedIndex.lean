import Statements.PairInduction
import Statements.RankFiveUpper

/-! Consequences of the currently available scan estimates, with
one elementary padding constant across all physical widths. -/

namespace VASS.Ordinary

def reducedIndex (d : ℕ) := max 3 (d-3)

def ReducedUpper : Prop :=
  WitnessBound allCases reducedIndex ∧ SearchBound allCases reducedIndex

def OddCapWitness : Prop :=
  ∃ c, ∀ {d : ℕ} (A : Instance d) (m : ℕ), 3 ≤ m →
    ComponentCap A.graph (2*m+1) → Reachable A → Short A (cutoff (2*m-2) c A.size)

def OddCapSearch : Prop :=
  ∃ c b, ∀ {d : ℕ} (A : Instance d) (m : ℕ), 3 ≤ m → 2*m+1 ≤ d →
    ComponentCap A.graph (2*m+1) →
    let answer := A.decideWith (2*m-2) c
    (answer.yes = true ↔ Reachable A) ∧ answer.work ≤ cutoff (2*m-2) b A.size

def throughSeven (d : ℕ) (_ : Instance d) := 5 ≤ d ∧ d ≤ 7

def ThroughSeven : Prop :=
  WitnessBound throughSeven ceilingIndex ∧ SearchBound throughSeven ceilingIndex

end VASS.Ordinary
