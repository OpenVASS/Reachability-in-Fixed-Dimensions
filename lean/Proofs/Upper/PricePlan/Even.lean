import Statements.EvenPlans
import Proofs.Upper.PricePlan.Theorem
import Proofs.Upper.SparePayment.Theorem

namespace VASS.Ordinary

theorem even_from_plans : EvenPlans := by
  intro hp hs hr
  have h := Raw.Terminal.Mixed.Pair.paired_from_prices
    (Travel.Pricing.high_from_plans hp) hs hr
  exact ⟨h.1,h.2.1⟩

end VASS.Ordinary
