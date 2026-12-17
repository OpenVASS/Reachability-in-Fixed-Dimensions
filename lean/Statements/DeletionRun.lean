import Statements.DeletionStages
import Statements.Normalization

/-! WA D.4–D.6. Normalize a mixed calculation to the stopping estimate.
The multiplier n is displayed explicitly so all quantities are integral
before pairing with real prices. -/

namespace VASS.Ordinary.Travel.Pricing.Shorten

variable {d : ℕ} {K : Type}

def references (n : ℕ) (m : K → ℕ) := fun a => n*m a

def amplify (n : ℕ) (e : K → Holding d) := fun a => Holding.multiply n (e a)

def repeatBound [Fintype K] (C E : ℕ) (e : K → Holding d) :=
  multiplier C E (size e) (peaks e) ^ limit C E

def DeletionRun : Prop :=
  ∀ {d : ℕ} {I J K O P : Type} [Fintype K] [Fintype I] [Fintype J] [Fintype O] [Fintype P]
    (S : Setup) (t : K → Term d I J) (A : K → O → Arc d → ℤ) (U : K → P → Arc d → ℤ)
    (b θ T : ℝ) (E M D R : ℕ) (m : K → ℕ) (e : K → Holding d),
    Rules S t A U b θ E M D R → 0 ≤ T → Held S t b T E D m e →
    (∀ a, repeatBound S.coeff E e * m a ≤ D) →
    ∃ n y, 1 ≤ n ∧ n ≤ repeatBound S.coeff E e ∧ Held S t b (n*T) E D (references n m) y ∧
      E * size y ≤ E * S.coeff * target A y + n * size e ∧
      gain t (references n m) y ≤ n * gain t m e ∧
      potential t A U S.coeff θ (references n m) y ≤ n * potential t A U S.coeff θ m e ∧
      -(n*T) ≤ E * (gain t (references n m) y + b * size y)

end VASS.Ordinary.Travel.Pricing.Shorten
