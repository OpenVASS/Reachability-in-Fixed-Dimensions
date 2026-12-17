import Statements.GeneralStart

/-! WA C.6–C.9. The simultaneous estimate for A and the loss part of H.
The coefficient and the number of rounds use only the width and the
uniform bound of the prepared rounds. -/

namespace VASS.Ordinary.Travel.Pricing

namespace Joint

def block (p : ℕ) := (p+1)^2+1

def steps (p : ℕ) := (p+1)*block p+1

def rounds (p : ℕ) := Loss.steps p + steps p + 1

def growth (p : ℕ) := (100+128*Loss.exponent (Loss.steps p))*200

noncomputable def coeff (m : ℝ) (p n : ℕ) := m^((growth p)^n)

noncomputable def bound (m : ℝ) (p : ℕ) := coeff m p (steps p)

end Joint

def JointPrices : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype O] [DecidableEq O]
    (A : Data) (m : ℝ),
    Rounds d (Fintype.card I) (Fintype.card J) m (Joint.rounds A.width) A →
    Through d I J K O A (Joint.bound m A.width) A.width ∧
    HighBelow d I J K O A m (Joint.bound m A.width) (A.width+1)

end VASS.Ordinary.Travel.Pricing
