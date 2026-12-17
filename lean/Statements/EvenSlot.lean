import Statements.ReducedIndex
import Statements.Single

/-! A single initial slot can discharge its highest rank before
the internal paired induction. -/

namespace VASS.Ordinary

def EvenSlotWitness : Prop :=
  ∃ c, ∀ {d : ℕ} (A : Instance d) (m : ℕ), 3 ≤ m →
    TopSlot A (2*m+2) → Reachable A → Short A (cutoff (2*m-2) c A.size)

def EvenSlotSearch : Prop :=
  ∃ c b, ∀ {d : ℕ} (A : Instance d) (m : ℕ), 3 ≤ m → 2*m+2 ≤ d →
    TopSlot A (2*m+2) →
    let answer := A.decideWith (2*m-2) c
    (answer.yes = true ↔ Reachable A) ∧ answer.work ≤ cutoff (2*m-2) b A.size

def evenConnected (d : ℕ) (A : Instance d) := evenCase d A ∧ A.stronglyConnected

def EvenConnectedUpper : Prop :=
  WitnessBound evenConnected (fun d => max 3 (d-4)) ∧
  SearchBound evenConnected (fun d => max 3 (d-4))

/-- Two sufficient conditions for the half index at width eight. -/
def eightSlot (d : ℕ) (A : Instance d) :=
  d = 8 ∧ (A.stronglyConnected ∨ ComponentCap A.graph 7)

def EightSlotUpper : Prop :=
  WitnessBound eightSlot floorIndex ∧ SearchBound eightSlot floorIndex

end VASS.Ordinary
