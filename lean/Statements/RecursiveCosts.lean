import Statements.GapLetters

/-! Costs of the induction on the number of stock tests
(HR §3.3). N+1 bounds the number of pieces. Each level has
two divisions by visit counts, then a division by N+1.
The scene can grow polynomially at each level. The same
ambient size Y is used in all calls to the preceding index. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer
open Outer.Alphabet Outer.RankSelection

variable {d : ℕ}

def nextSize (N L : ℕ) := ((expanded (expanded L)+1)*2+1)*(N+1)

def room (N L o : ℕ) := (L+N+10)^(16^o)

noncomputable def testCount (d P N B o : ℕ) :=
  let A := Fintype.card (Letter d P)
  (2*d+4+(A+N+1)+B) ^ ((4*(A+1))^o)

noncomputable def capacity (f Y o h : ℕ) :=
  Y^(2*o) * selectionCost f 3 1 (Y+h)

def RecursiveCosts : Prop :=
  (∀ N L o, room N (nextSize N L) o ≤ room N L (o+1)) ∧
  (∀ d P N B o,
    let A := Fintype.card (Letter d P)
    testCost d (A+(N+1)*testCount d P N B o) A ≤ testCount d P N B (o+1)) ∧
  (∀ g b, ∃ t, ∀ d P D, d ≤ D → P ≤ D →
    testCount d P (selectionCost g 3 1 D) (selectionCost b 3 1 D) d ≤
      selectionCost t 3 1 D) ∧
  (∀ g f, ∃ t, ∀ d D L h, d ≤ L → D ≤ L →
    capacity f (room (selectionCost g 3 1 D) L d) d h ≤ selectionCost t 3 1 (L+h))

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
