import Statements.DatedPrices

/-! WA B.1 and CI. The coefficient C is chosen before the precision
denominator E or the word and base bound M. For fixed C and E the
power test is polynomial in M. -/

namespace VASS.Ordinary.Travel.Pricing

def pricePower (C E M : ℕ) := (C+E+M+2)^((C+E+2)^16)

def Data.initial (k i L C E M : ℕ) : Data :=
  ⟨i+1,k,L,1,E,M,pricePower C E M⟩

def PricePlan (d k i j L C : ℕ) :=
  1 ≤ C ∧ ∃ m : ℕ, L ≤ m ∧ m ≤ C ∧
    Joint.bound m (i+1) ≤ C ∧ Common.bound m (i+1) ≤ C ∧
    ∀ E, 1 ≤ E → ∀ M,
      Rounds d i j m (Common.rounds (i+1)) (Data.initial k i L C E M)

def UniformPlans : Prop :=
  ∃ c, 1 ≤ c ∧ ∀ L, 1 ≤ L → ∀ d i j, d ≤ L → i ≤ L → j ≤ L →
    ∃ C, C ≤ Raw.Terminal.selectionCost c 3 1 L ∧ PricePlan d d i j L C

def PlanPrices : Prop := UniformPlans → HighPrices

end VASS.Ordinary.Travel.Pricing
