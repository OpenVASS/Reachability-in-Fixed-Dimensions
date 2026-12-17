import Statements.SampledTravel

/-! Uniform control of the movement assignment for every later
sample and every choice of fixed observations. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d n : ℕ}

structure Weighed (V : Space d) (O T : Finset (Fin d)) (x : Stock d)
    (f : Fin n → Stock d) (ρ : ℕ → Stock d) (s : ℝ) (K : ℕ) : Prop where
  space : ∀ t, f t ∈ V
  paid : Ledger.Paid T x (List.ofFn f)
  priced : PricesAt T x f ρ s
  bound : ∀ (U : Finset (Fin d)) (a : ℕ → ℝ) (z : Stock d) (M F : ℝ),
    U ⊆ T → Sample U x (List.ofFn f) a M F → FixedOff U n ρ a z →
    let q := discount f a
    travel Finset.univ q ≤ K * (M + F + s + travel (O \ U) [q.sum])

def AssignmentAt (c : ℕ) :=
  ∀ {d P D a b : ℕ} (G : List (Arc d)) (A : Chunk d) (V : Space d)
    (I : Letter d P) (O T : Finset (Fin d)) (x : Stock d) (p : List (Stock d)) (s : ℝ),
    Market G A V I D a b → T ⊆ O → AtCuts G A a b p → Ledger.Paid T x p → 0 < s →
    ∃ (f : Fin p.length → Stock d) (ρ : ℕ → Stock d),
      Improves G A I O T x a b p (List.ofFn f) ∧
      Weighed V O T x f ρ s (selectionCost c 3 1 D)

def SamplePlan : Prop := ∃ c, AssignmentAt c

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
