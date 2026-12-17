import Statements.Entrance
import Statements.Upper

/-! Quantitative estimates for TQ A.2 and A.3. The degree does not
depend on update magnitudes, expanded graph sizes or store capacities. -/

namespace VASS.Ordinary.Travel

def shortPower (d : ℕ) := (d+3)^(d+1)+1

def accessGrade (d : ℕ) := (d+1)*(shortPower d + d + 20)

def gainGrade (d : ℕ) := (d*d+1)*(accessGrade d + shortPower d + 4*d + 80)

def GainPolynomial : Prop :=
  ∀ d L V, gainSize d L V ≤ (2+d+L+V)^(2^gainGrade d)

def NativeGrowth : Prop :=
  ∃ c, ∀ d l z,
    let W := elementary c (d+l+z)
    nativeSize d l z ≤ W ∧ listBudget d l z ≤ W ∧ routeSlope d l z ≤ W

def RoutePolynomial : Prop :=
  ∀ d L V X n,
    routeHeight d L V X n ≤ (2+d+L+V+X)^(2^(n*((d+1)*(5*d+50))))

end VASS.Ordinary.Travel
