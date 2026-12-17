import Statements.LowWindows

/-! The common mixture of LR §4. One plan handles all
successful intervals, including overlaps across different
families of tests. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer
open Outer.Alphabet Outer.RankSelection

variable {d : ℕ}

def segment (p : List (Stock d)) (i j : ℕ) := (p.drop i).take (j-i)

def MixedFloor (V : Space d) (T : Finset (Fin d)) (x : Stock d) (q : List (Stock d))
    (bad : Finset (Window d)) (α : ℝ) :=
  ∀ i ≤ q.length, (∀ w ∈ bad, ¬w.contains i) →
    ∀ R ⊆ T, rankOn V R = rankOn V T → α ≤ levelAt R x q i

def mixFactor (d M K : ℕ) := 2*(M+1)*(2^d*(M+1)+1)*(K+1)

def MixAt (c : ℕ) :=
  ∀ {d P D a b M : ℕ} (G : List (Arc d)) (A : Chunk d) (V : Space d)
    (I : Letter d P) (T : Finset (Fin d)) (x : Stock d) (p : List (Stock d)) (s : ℝ),
    Market G A V I D a b → AtCuts G A a b p → Ledger.Paid T x p → 0 < s →
    travel Finset.univ p ≤ M*s →
    let K := selectionCost c 3 1 (D+1)
    ∃ (q : List (Stock d)) (bad : Finset (Window d)), Improves G A I T T x a b p q ∧
      bad.card ≤ 2^d*K ∧ (∀ w ∈ bad, w.low V T x p s) ∧
      MixedFloor V T x q bad (s / mixFactor d M K) ∧
      travel Finset.univ [p.sum-q.sum] ≤ s ∧
      ∀ i j, travel Finset.univ (segment q i j) ≤ travel Finset.univ (segment p i j) + s

def CommonMixture : Prop := FL.ForcedLows → ∃ c, 1 ≤ c ∧ MixAt c

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
