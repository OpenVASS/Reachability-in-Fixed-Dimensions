import Statements.SampleBlocks

/-! On one segment, omit stock tests where the price cannot
change. Charge the signed total only on the omitted tests. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger

def SegmentPrice : Prop :=
  ∀ {d n K : ℕ} (V : Space d) (T U : Finset (Fin d)) (x : Stock d)
    (f : Fin n → Stock d) (ρ : ℕ → Stock d) (s : ℝ)
    (u v w : List (Stock d)) (M : ℝ),
    Weighed V T T x f ρ s K → U ⊆ T → List.ofFn f = u++v++w →
    0 ≤ M → Roof U (x+u.sum) v M →
    (∀ i ∈ T \ U, ∀ p, p <+: v → s < (x+u.sum+p.sum) i) →
    travel Finset.univ v ≤ K * (3*M + s + travel (T \ U) [v.sum])

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
