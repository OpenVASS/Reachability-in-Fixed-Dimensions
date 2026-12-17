import Proofs.Upper.ShortStep.Theorem
import Proofs.Upper.PriceStep.Even

/-! The uniform positive price and single-visit retention estimates
are now unconditional. The remaining inputs to the even-dimensional
target concern joint selection and the higher-rank requests. -/

namespace VASS.Ordinary

open Travel.Pricing

namespace Raw.Terminal.Retain

theorem uniform_prices : UniformPrices := return_prices high_prices

theorem uniform_retention : UniformRetention := uniform_transfer uniform_prices

end Raw.Terminal.Retain

theorem even_after_pricing : EvenSelection :=
  even_from_shortening CI.short_step

end VASS.Ordinary
