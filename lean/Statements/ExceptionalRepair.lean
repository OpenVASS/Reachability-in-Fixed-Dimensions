import Statements.CommonMixture

/-! HR §3.2 after the mixture. Repair one bounded-variation
word per exception. Each complementary word needs a single
application of the common floor rule, with two possible
isolated steps. The exceptions may overlap. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer
open Outer.Alphabet Outer.RankSelection

variable {d : ℕ}

def RepairAt (c : ℕ) :=
  ∀ {d P D a b : ℕ} (G : List (Arc d)) (A : Chunk d) (V : Space d)
    (I : Letter d P) (T : Finset (Fin d)) (x : Stock d) (p : List (Stock d))
    (bad : Finset (Window d)) (α ε : ℝ),
    Market G A V I D a b → AtCuts G A a b p → Ledger.Paid T x p → T.Nonempty →
    0 < gap V T x → α ≤ gap V T x → 0 ≤ ε → MixedFloor V T x p bad α →
    (∀ w ∈ bad, w.first ≤ w.last ∧ w.last ≤ p.length ∧
      travel Finset.univ (segment p w.first w.last) ≤ ε) →
    ∃ q, Improves G A I T T x a b p q ∧ travel Finset.univ [p.sum-q.sum] ≤ bad.card*ε ∧
      ∃ n ≤ (selectionCost c 3 1 D+3)*bad.card+3, Pieces V T α x q n

def ExceptionalRepair : Prop := IntervalPrices → ∃ c, RepairAt c

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
