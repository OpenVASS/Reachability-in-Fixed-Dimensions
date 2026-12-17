import Proofs.Upper.FLTransfer.Absorb
import Proofs.Upper.FLPrices.Uniform
import Proofs.Upper.FLPrices.Common

/-! Choose the price plan before the word size and the precision.
Its peak coefficient is exactly the one in the offset estimate. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Linear Travel Travel.Pricing

theorem peak_coefficient (d L A C : ℕ) :
    PriceRecords.peakCoeff d L A C =
      3*C^4*((1+C^4)*(d+1+2*(2*(d+1)*((d+1)*L)+1))+(1+4*d*A)) := rfl

theorem uniform_parameters (plans : UniformPlans) :
    ∃ c, 1 ≤ c ∧ ∀ d P D : ℕ, d ≤ D → P ≤ D →
      let L := querySize d P D
      let A := Shift.cost d D 1 + 2
      ∃ C, PricePlan (d+1) (d+1) d (Fintype.card (Tests d P)) L C ∧
        let K := PriceRecords.peakCoeff d L A C
        let N := stretchBound d A K d
        8*(N+1)*(N+1+d*D)+N+3 ≤ selectionCost c 3 1 D := by
  obtain ⟨e,_,he⟩ := query_plans plans
  obtain ⟨c,hc,h⟩ := absorb e
  refine ⟨c,hc,?_⟩
  intro d P D hd hP
  obtain ⟨C,hC,plan⟩ := he d P D
  exact ⟨C,plan,h d P D C hd hP hC⟩

end VASS.Ordinary.Raw.Terminal.Redemption.FL
