import Proofs.Upper.SparePayment.Selection
import Proofs.Upper.QuietPayment.Theorem
import Proofs.Upper.ReturnPrices.Theorem
import Proofs.Upper.RoomRequests.Theorem

/-! Remaining hypotheses for the even bound, with the price calculation,
the joint selection at index three and the higher requests separated. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Retain

theorem room_of_spare {d r : ℕ} (hr : 3 ≤ r) (hu : UniformRetention)
    (hs : SparePayment d r) : RoomPayment d r :=
  room_of_silent (silent_of_quiet (quiet_of_spare hr hu hs))

theorem eight_from_spare (hu : UniformRetention) (hs : SparePayment 8 3) : EightUpper :=
  eight_from_room (room_of_spare le_rfl hu hs)

end VASS.Ordinary.Raw.Terminal.Outer

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Travel Retain Outer

theorem paired_spare (hu : UniformRetention) (hs : SparePayment 8 3)
    (higher : HigherRequests) :
    EvenBound ∧ SearchBound evenCase floorIndex ∧
    CeilingBound ∧ SearchBound allCases ceilingIndex :=
  paired_room (room_of_spare le_rfl hu hs) higher

theorem paired_from_prices (hp : Pricing.HighPrices) (hs : SparePayment 8 3)
    (higher : HigherRequests) :
    EvenBound ∧ SearchBound evenCase floorIndex ∧
    CeilingBound ∧ SearchBound allCases ceilingIndex :=
  paired_spare (retention_from_high hp) hs higher

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
