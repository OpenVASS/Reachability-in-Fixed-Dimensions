import Statements.EvenHalf
import Proofs.Upper.EvenPrices.Theorem
import Proofs.Upper.RecoveredPrices.Theorem
import Proofs.Upper.ForcedLows.Theorem

/-!
Discharge the two remaining local estimates of HR. The
interval price rule supplies one assignment simultaneously
for all the intervals. The forced low readings theorem
supplies the bound for repeated separated requests.
-/

namespace VASS.Ordinary

open Raw.Terminal.Redemption

theorem even_half : EvenHalf :=
  even_from_prices Plain.HR.interval_prices FL.forced_lows

theorem even_bound : EvenBound := even_half.1

theorem even_search : SearchBound evenCase floorIndex := even_half.2

end VASS.Ordinary
