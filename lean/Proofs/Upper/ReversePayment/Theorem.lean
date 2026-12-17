import Proofs.Upper.ReversePayment.Pays
import Proofs.Upper.ReversePayment.Value
import Proofs.Upper.ReversePayment.Boundary

namespace VASS.Linear.Timeline

open Matrix

theorem reverse_payment : ReversePayment := by
  intro n I J K _ _ _ P v x q h hc hp hh
  exact ⟨reverse_pays hp hc q hh,reverse_rate q P v x h,reverse_input q P v x h,
    charge_le hp hc.request q hh,fun _ => reverse_value q P v x,reverse_total q P v x h,
    reverse_cost v x h⟩

end VASS.Linear.Timeline
