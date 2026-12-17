import Statements.SegmentPrice

/-! The uniform estimate for every single segment with a stock
cap on a subset of full projected rank. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Outer.RankSelection

def EconomicalSamples : Prop :=
  ∀ c, ∃ b, ∀ {d n D : ℕ} (V : Space d) (T : Finset (Fin d)) (x : Stock d)
    (f : Fin n → Stock d) (ρ : ℕ → Stock d) (s : ℝ),
    d ≤ D → SmallKernel V D → 0 < s →
    Weighed V T T x f ρ s (selectionCost c 3 1 D) →
    Economical V T x (List.ofFn f) s (selectionCost b 3 1 D)

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
