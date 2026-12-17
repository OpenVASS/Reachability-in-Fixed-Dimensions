import Statements.SplitVisit

/-! One global step, independent of the rank bound. The order runs
from high to low ranks. Lower rank counts may increase, subject only
to the next bound on the entire instance. -/

namespace VASS.Ordinary.Raw.Chain

variable {d : ℕ}

structure Problem (s : Chain d) (L : ℕ) : Prop where
  positive : 0 < L
  dim : d ≤ L
  size : s.size ≤ L
  first : Linear.Bounded L s.first
  last : Linear.Bounded L s.last
  ready : Ready L s

def Decreases (r s : Chain d) :=
  ∃ i, 0 < i ∧ above i r < above i s ∧ ∀ j, i < j → above j r = above j s

structure Change (r s : Chain d) : Prop where
  first : r.first = s.first
  last : r.last = s.last
  smaller : Decreases r s
  project : ∀ x y k, r.Exec x y k → s.Exec x y k

def RankStep : Prop :=
  ∃ c, ∀ {d : ℕ} (s : Chain d) (L : ℕ), s.Problem L →
    let M := elementary c L
    s.Closed M ∨ ∃ r, r.Problem M ∧ Change r s

end VASS.Ordinary.Raw.Chain
