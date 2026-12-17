import Proofs.Upper.PolarPayment.Floor
import Proofs.Upper.PolarPayment.Quiet
import Proofs.Upper.PolarPayment.Silent
import Proofs.Upper.ReturnPrices.Theorem
import Proofs.Upper.PhysicalRetention.Theorem
import Proofs.Upper.DriftHigher.Theorem

/-! Reduction to the price theorem, unplaced polar payments and the
remaining higher cases. The middle implication uses a single pair of
parameters across all predecessor indices. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Retain

theorem room_from_polar (hp : Pricing.HighPrices) (hu : PolarPayment) : UniformRoom :=
  uniform_room (uniform_silent (uniform_quiet (uniform_physical (return_prices hp))
    (Alphabet.polar_floor hu)))

end VASS.Ordinary.Raw.Terminal.Outer

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Travel Outer

theorem paired_from_polar {a e : ℕ} (hp : Pricing.HighPrices) (hu : PolarPayment)
    (hh : DriftHigher a e) :
    EvenBound ∧ SearchBound evenCase floorIndex ∧
    CeilingBound ∧ SearchBound allCases ceilingIndex :=
  paired_drift (room_from_polar hp hu) hh

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
