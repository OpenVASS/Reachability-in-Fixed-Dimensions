import Statements.EvenShortening
import Statements.BandCost

/-! The remaining selection inputs after the price recursion.
The uniform witness and deterministic search have the same index
and apply to all ordinary binary inputs of even dimension at least six. -/

namespace VASS.Ordinary

open Raw.Terminal.Outer

def EvenSelection : Prop :=
  SparePayment 8 3 → HigherRequests → EvenBound ∧ SearchBound evenCase floorIndex

end VASS.Ordinary
