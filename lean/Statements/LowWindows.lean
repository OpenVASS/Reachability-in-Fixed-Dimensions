import Statements.CutLifts

/-! HR §3.2, LR §4. Separate the intervals where the
original stock is small into two finite families. The number
of exceptions uses only the incoming local size. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer
open Outer.Alphabet Outer.RankSelection

variable {d : ℕ}

structure Window (d : ℕ) where
  tests : Finset (Fin d)
  first : ℕ
  last : ℕ

def Window.contains (w : Window d) (i : ℕ) := w.first ≤ i ∧ i ≤ w.last

def Window.low (w : Window d) (V : Space d) (T : Finset (Fin d)) (x : Stock d)
    (p : List (Stock d)) (s : ℝ) :=
  w.tests ⊆ T ∧ rankOn V w.tests = rankOn V T ∧ w.first ≤ w.last ∧ w.last ≤ p.length ∧
  ∀ i, w.contains i → levelAt w.tests x p i ≤ 2*s

def CoveredBy (V : Space d) (T : Finset (Fin d)) (x : Stock d)
    (p : List (Stock d)) (s : ℝ) (good bad : Finset (Window d)) :=
  ∀ R ⊆ T, rankOn V R = rankOn V T → ∀ i ≤ p.length, levelAt R x p i < s →
    ∃ w, (w ∈ good ∨ w ∈ bad) ∧ w.tests = R ∧ w.contains i

def WindowsAt (c : ℕ) :=
  ∀ {d P D a b M : ℕ} (G : List (Arc d)) (A : Chunk d) (V : Space d)
    (I : Letter d P) (T : Finset (Fin d)) (x : Stock d) (p : List (Stock d)) (s : ℝ),
    Market G A V I D a b → AtCuts G A a b p → Ledger.Paid T x p → 0 < s →
    travel Finset.univ p ≤ M*s →
    let K := selectionCost c 3 1 (D+1)
    ∃ good bad, CoveredBy V T x p s good bad ∧
      good.card ≤ 2^d*(M+1) ∧ bad.card ≤ 2^d*K ∧
      (∀ w ∈ good, w.tests ⊆ T ∧ CanRaise G A I T w.tests x a b p s K w.first w.last) ∧
      ∀ w ∈ bad, w.low V T x p s

def LowWindows : Prop := FL.ForcedLows → ∃ c, 1 ≤ c ∧ WindowsAt c

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
