import Proofs.Upper.ForcedLows.Combine
import Proofs.Upper.JointPrices.Theorem
import Proofs.Upper.ShortStep.Theorem

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Travel.Pricing

theorem forced_lows : ForcedLows :=
  forced_lows_of_plans arbitrary_high uniform_plans

end VASS.Ordinary.Raw.Terminal.Redemption.FL
