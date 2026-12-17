import Statements.PaidDeletion

/-! WA D.4–D.6. Combine price, target and refined measurements in a
single potential. The gain and potential cannot increase during
a paid revision. The maximum charge obeys the normalization rule. -/

namespace VASS.Ordinary.Travel.Pricing.Shorten

variable {d : ℕ} {I J K O P : Type} [Fintype K]

def size (e : K → Holding d) := lengthSum (words e)

def activeCount (e : K → Holding d) := ∑ a, (e a).active

def target [Fintype O] (A : K → O → Arc d → ℤ) (e : K → Holding d) :=
  normI (observe A (words e))

noncomputable def gain [Fintype I] (t : K → Term d I J) (m : K → ℕ) (e : K → Holding d) :=
  ∑ a, (t a).gain (m a) (words e a)

noncomputable def potential [Fintype I] [Fintype O] [Fintype P]
    (t : K → Term d I J) (A : K → O → Arc d → ℤ) (U : K → P → Arc d → ℤ)
    (C : ℕ) (θ : ℝ) (m : K → ℕ) (e : K → Holding d) :=
  gain t m e + θ * ((targetWeight C:ℝ) * target A e - localSize U (words e))

def PotentialStep : Prop :=
  ∀ {d : ℕ} {I J K O P : Type} [Fintype I] [Fintype K] [Fintype O] [Fintype P]
    (t : K → Term d I J) (A : K → O → Arc d → ℤ) (U : K → P → Arc d → ℤ)
    (B C D L : ℕ) (θ : ℝ) (m : K → ℕ) (e y : K → Holding d) (f : K → List (Arc d)),
    0 ≤ θ → L ≤ B → Fintype.card K * B ≤ C → Static t A U B C θ →
    (∀ a, (e a).sound (queries t a) D) → Deletion (queries t) A L e y f →
    ∃ (z : K → Holding d) (g : K → List (Arc d)),
      (∀ a, Holding.Revision (queries t a) L (e a) (z a) (g a)) ∧
      activeCount z = activeCount e ∧ size z < size e ∧
      peaks z + C * size z ≤ peaks e + C * size e ∧
      gain t m z ≤ gain t m e ∧ potential t A U C θ m z ≤ potential t A U C θ m e

end VASS.Ordinary.Travel.Pricing.Shorten
