import Statements.RankSchedule
import Statements.GapTop

/-! A local sufficient condition for the even bound. At level one the
ordinary chain is treated as a whole, with only its two ends fixed.
The second alternative leaves room for extra return requirements. -/

namespace VASS.Ordinary

open Budget Raw

def OrdinaryEnd (x : ℕ) (P : ℕ → Prop) : Prop :=
  ∃ d, ∃ s : Chain d, s.Problem x ∧ Chain.above 4 s = 0 ∧
    ∀ y, s.Closed y → P y

/-- For physical width 2i, only a route actually containing a visit
of rank at least i+2 requires a new initial descent. Local changes
need not come with a complete history or a witness length estimate. -/
structure PairedSteps (b : ℕ) (T : ℕ → Requests) : Prop extends RecursiveStages b T where
  bottom : ∀ x P, T 1 x P → OrdinaryEnd x P ∨ ∃ y ≤ elementary b x, P y
  start : ∀ {d i : ℕ} (s : Chain d) (L : ℕ), d = 2*i → 3 ≤ i →
    s.Problem L → 0 < Chain.above (i+2) s → Outermost b i L T s.Closed

def PairedReduction : Prop :=
  ∃ a, ∀ b, a ≤ b → ∀ T, PairedSteps b T →
    EvenBound ∧ SearchBound evenCase floorIndex ∧
    CeilingBound ∧ SearchBound allCases ceilingIndex

/-- The rank-three gap theorem and the single-component first step
both apply with a supplied cap. The unrestricted indices are obtained
by taking the physical width as that cap. -/
def ThreeRankBounds : Prop :=
  BaseRankWitness 3 ∧ BaseRankSearch 3 ∧ TopRankWitness 3 ∧ TopRankSearch 3 ∧
  WitnessBound general (fun d => max 2 (d-1)) ∧ SearchBound general (fun d => max 2 (d-1)) ∧
  WitnessBound connected (fun d => max 2 (d-2)) ∧ SearchBound connected (fun d => max 2 (d-2))

/-- No local progress premise is needed for inputs satisfying either
of the two graph tests. -/
def lowerRanks (d : ℕ) (A : Instance d) :=
  6 ≤ d ∧ (ComponentCap A.graph (floorIndex d + 1) ∨ TopSlot A (floorIndex d + 2))

def LowerRanksBound : Prop :=
  WitnessBound lowerRanks floorIndex ∧ SearchBound lowerRanks floorIndex

end VASS.Ordinary
