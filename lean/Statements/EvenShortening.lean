import Statements.EvenPlans
import Statements.PreparedStage

/-! The exact target after accounting for the whole construction
of Theorem C. The remaining price hypothesis is the single
shortening induction step at the size bounds of CI. -/

namespace VASS.Ordinary

open Raw.Terminal.Outer Travel.Pricing

def EvenShortening : Prop :=
  CI.ShortStep → SparePayment 8 3 → HigherRequests →
    EvenBound ∧ SearchBound evenCase floorIndex

end VASS.Ordinary
