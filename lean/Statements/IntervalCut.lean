import Statements.Transverse
import Statements.Narrow

/-! The remaining ordinary port test can be confined to an interval
with large gain and ample reserves on all other moving coordinates.
Its ends have at most one unfunded site each. The same cuts apply at
every gap that separates the price from the work stocks. -/

namespace VASS.Ordinary.Raw.Reward

variable {d : ℕ}

def FundedEnd (J : Journey d) (F : ℕ) :=
  ∃ i, ∀ j, Unfunded J F j → j = i

def Reserves (J : Journey d) (π : Price d) (i j : Fin d) (T : ℕ) :=
  ∀ l, l ≠ i → l ≠ j → ActiveAt J.graph π l →
    T ≤ min (J.start.stock l) (J.finish.stock l)

def IntervalCut : Prop :=
  ∀ a, ∃ b, ∀ {d : ℕ} (J : Journey d) (π : Price d) (i j k : Fin d) (σ : ℤ)
    (L F : ℕ), 0 < L → d ≤ L → Served L J → Sector J π i j k σ F L →
    Distant (unpaid π J.graph) i k σ L →
    let K := elementary b L
    K ≤ F → K * (1+π.total J.start J.finish) ≤ room J i j →
    ∃ (u w v : List (Arc d)) (x y : Config d) (M : ℕ),
      J.word = u ++ w ++ v ∧ Run J.graph J.start u x ∧ Run J.graph x w y ∧
      Run J.graph y v J.finish ∧ FundedEnd ⟨J.graph,u,J.start,x⟩ K ∧
      FundedEnd ⟨J.graph,v,y,J.finish⟩ K ∧
      let I : Journey d := ⟨J.graph,w,x,y⟩
      room J i j ≤ M ∧ room I i j ≤ M ∧
      ((elementary a L*M : ℕ) : ℤ) ≤ gain k σ w ∧ Reserves I π i j (elementary a L*M)

def InteriorInterval : Prop :=
  ∃ a b, ∀ {d : ℕ} (J : Journey d) (π : Price d) (i j k : Fin d) (σ : ℤ)
    (L M B R : ℕ), 0 < L → d ≤ L → Served L J → cycleRank J.graph = 3 →
    π.Proper J.graph → π.Small L → Opposite J.graph π i j L → σ.natAbs = 1 →
    (∃ C : Chart d, C.Valid J.graph π i k L) → ¬Repeatable (unpaid π J.graph) i k σ →
    i ≠ j → room J i j ≤ M → ((elementary a L*M : ℕ) : ℤ) ≤ gain k σ J.word →
    Reserves J π i j (elementary a L*M) → elementary b L ≤ B → 6 ≤ B → B^b ≤ R →
    π.total J.start J.finish < 2^(B+1) → 2^R ≤ M →
    Compact J.graph J.start J.finish (B^b) R

def IntervalImplication : Prop := InteriorInterval → Chain.GapPorts 3

end VASS.Ordinary.Raw.Reward
