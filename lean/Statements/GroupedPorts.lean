import Statements.Minima

/-! Lift local port systems through positive guard grouping.
At rank three the challenge may assume physical rows are already
separated on the cycle space. -/

namespace VASS.Ordinary.Raw

open Chain

def GroupedPorts : Prop :=
  ∀ {d : ℕ} (J K : Journey d) (D M : ℕ), Grouped J K M →
    HasPorts K D → HasPorts J (D+M+d+2)

def SeparatedTest (k : ℕ) :=
  ∃ c, ∀ {d : ℕ} (J : Journey d) (L : ℕ),
    0 < L → d ≤ L → Ready L (.visit J) → cycleRank J.graph = k →
    Separated J.graph → HasPorts J (elementary c L)

def GroupingRule : Prop :=
  ∀ k, SeparatedTest k ↔ ExactTest k

def SeparatedTwin (a e t f : ℕ) :=
  ∃ c, ∀ {d : ℕ} (J : Journey d) (L : ℕ),
    0 < L → d ≤ L → Ready L (.visit J) → cycleRank J.graph = 3 →
    Separated J.graph → Residual J (elementary t L) →
    NearBoundary J (elementary a L) (elementary e L) →
    (∃ i j, i ≠ j ∧ Unfunded J (elementary f L) i ∧ Unfunded J (elementary f L) j) →
    HasPorts J (elementary c L)

def SeparatedImplication : Prop :=
  ∃ a, ∀ e t f, SeparatedTwin a e t f ↔ GapPorts 3

end VASS.Ordinary.Raw
