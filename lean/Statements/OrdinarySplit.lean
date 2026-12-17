import Statements.DonorPrefix

/-! HR class B is the ordinary rule. Once it holds, the reserved
splitting rule alone suffices for the uniform even upper bound. -/

namespace VASS.Ordinary

def EvenFromRenewal : Prop :=
  Raw.Terminal.Redemption.Plain.Renewal →
    EvenBound ∧ SearchBound evenCase floorIndex

end VASS.Ordinary
