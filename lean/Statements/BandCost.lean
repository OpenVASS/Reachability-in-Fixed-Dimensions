import Statements.BandLoop

/-! CI §3. One uniform polynomial degree for every pass through
the band loop, then one elementary bound covering all the bands.
The number of bands may depend on the numerical price coefficient. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

def BandDegree : Prop :=
  ∃ a, ∀ d i j C L, ∃ A, 1 ≤ A ∧ A ≤ elementary a (d+i+j+C+L) ∧
    ∀ m, (buildBand d i j C L m).top + (buildBand d i j C L m).required j + 2 ≤ (m+2)^A

def BandCost : Prop :=
  ∃ a, ∀ d i j C L, Covers d i j C L (elementary a (d+i+j+C+L))

end VASS.Ordinary.Travel.Pricing.Tiles
