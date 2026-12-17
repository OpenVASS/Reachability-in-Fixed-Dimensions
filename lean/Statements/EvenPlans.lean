import Statements.PricePlan
import Statements.SparePayment
import Statements.HigherRequests
import Statements.Search

/-! Remaining inputs for the even-dimensional verification.
The price input asks for uniform preparations of finitely many
shortening stages. The two selection inputs have separate scopes. -/

namespace VASS.Ordinary

open Raw.Terminal.Outer Travel.Pricing

def EvenPlans : Prop :=
  UniformPlans → SparePayment 8 3 → HigherRequests →
    EvenBound ∧ SearchBound evenCase floorIndex

end VASS.Ordinary
