import Statements.LowPortions

/-! The two estimates needed from the price calculation.
Disjoint intervals use a single maximum and one signed total.
For LR §2 a single interval uses the stock only on a
full-rank subset. The same assignment works for all subsets. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer
open Outer.Alphabet Outer.RankSelection

variable {d : ℕ}

def Priced (O T : Finset (Fin d)) (x : Stock d)
    (p : List (Stock d)) (β : ℝ) (K : ℕ) :=
  ∀ (M F : ℝ) (q : List (Stock d)), 0 ≤ M → Intervals T M x p q F →
    travel T q ≤ K * (M + F + β + travel (O \ T) [q.sum])

def Economical (V : Space d) (T : Finset (Fin d)) (x : Stock d)
    (p : List (Stock d)) (s : ℝ) (K : ℕ) :=
  ∀ R ⊆ T, rankOn V R = rankOn V T →
    ∀ u q v, p = u++q++v → ∀ W, s ≤ W → Roof R (x+u.sum) q W →
      travel Finset.univ q ≤ K*W

structure Market (G : List (Arc d)) (A : Chunk d) (V : Space d)
    {P : ℕ} (I : Letter d P) (D a b : ℕ) : Prop where
  dim : d ≤ D
  width : P ≤ D+1
  updates : BoundUpdates G D
  small : SmallKernel V D
  graphs : CutGraphs G A D a b
  offers : ∀ i, a ≤ i → i < b → ∀ z, OfferedAt G A i z → z ∈ V ∧ I.admits z

def Improves {P : ℕ} (G : List (Arc d)) (A : Chunk d) (I : Letter d P)
    (O T : Finset (Fin d)) (x : Stock d) (a b : ℕ) (p q : List (Stock d)) :=
  AtCuts G A a b q ∧ Ledger.Paid T x q ∧ Budget I p q ∧ ∀ i ∈ O, q.sum i = p.sum i

def PriceAt (c : ℕ) :=
  ∀ {d P D a b : ℕ} (G : List (Arc d)) (A : Chunk d) (V : Space d)
    (I : Letter d P) (O T : Finset (Fin d)) (x : Stock d) (p : List (Stock d)) (s : ℝ),
    Market G A V I D a b → T ⊆ O → AtCuts G A a b p → Ledger.Paid T x p → 0 < s →
    let K := selectionCost c 3 1 D
    ∃ q, Improves G A I O T x a b p q ∧ Priced O T x q s K ∧
      (O = T → Economical V T x q s K)

def IntervalPrices : Prop := ∃ c, PriceAt c

def CheapAt (c : ℕ) :=
  ∀ {d P D a b : ℕ} (G : List (Arc d)) (A : Chunk d) (V : Space d)
    (I : Letter d P) (T : Finset (Fin d)) (x : Stock d) (p : List (Stock d)),
    Market G A V I D a b → T.Nonempty → AtCuts G A a b p → Ledger.Paid T x p →
    let β := gap V T x
    0 < β → ∃ q, Improves G A I T T x a b p q ∧
      ∃ n ≤ selectionCost c 3 1 D, Pieces V T β x q n

def FreeAt (c : ℕ) :=
  ∀ {d P D L a b : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (Z : Reservation d) (T : Finset (Fin d)) (x : Stock d) (p : List (Stock d)),
    let V := silentSpace H A.waiting
    Market G A V Z.cone D a b → cycleSpace G ≤ H → P ≤ D →
    Compatible Z G A P L a b → T.Nonempty → AtCuts G A a b p → Ledger.Paid T x p →
    Share V Z.older T (fees Z.cone) x (allowance p) (allowance Z.deposit)
      Z.credit Z.share Z.limit →
    let β := gap V T x
    Z.credit < β → ∃ q, Improves G A Z.cone Z.older T x a b p q ∧
      ∃ n ≤ selectionCost c 3 1 D, Pieces V T β x q n

def PricedPortions : Prop := IntervalPrices → ∃ c, CheapAt c ∧ FreeAt c

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
