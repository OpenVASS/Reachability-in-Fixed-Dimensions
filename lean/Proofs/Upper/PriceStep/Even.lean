import Statements.EvenShortening
import Proofs.Upper.PriceStep.Theorem
import Proofs.Upper.PricePlan.Even

namespace VASS.Ordinary

open Travel.Pricing

theorem high_from_shortening (hs : CI.ShortStep) : HighPrices :=
  high_from_plans (price_recursion CI.price_step hs)

theorem even_from_shortening : EvenShortening := by
  intro hs
  exact even_from_plans (price_recursion CI.price_step hs)

end VASS.Ordinary
