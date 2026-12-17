import Statements.SamplePlan

/-! Every finite concatenation of interval blocks is a
sample of the original list. The sum of its weighted endpoint
masses pays for the change of fraction at every shared cut. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Travel Linear Linear.Ordered Linear.Ledger Linear.Grouping

def SampleBlocks : Prop :=
  ∀ {d n : ℕ} (T : Finset (Fin d)) (x : Stock d) (f : Fin n → Stock d)
    (q : List (Stock d)) (M F : ℝ),
    Ledger.Paid T x (List.ofFn f) → 0 ≤ M → Intervals T M x (List.ofFn f) q F →
    ∃ a, Sample T x (List.ofFn f) a M F ∧ q = discount f a

def PricedSamples : Prop :=
  ∀ {d n K : ℕ} (V : Space d) (O T : Finset (Fin d)) (x : Stock d)
    (f : Fin n → Stock d) (ρ : ℕ → Stock d) (s : ℝ),
    Weighed V O T x f ρ s K → Priced O T x (List.ofFn f) s K

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
