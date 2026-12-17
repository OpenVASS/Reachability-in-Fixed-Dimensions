import Statements.DeletionRun

/-! WA D.6 for integral multiplicities. Local rows can be zero for the
first conclusion or define the refined spaces for the second. The
coefficient is independent of the bases and the requested precision. -/

namespace VASS.Ordinary.Travel.Pricing.Shorten

variable {d : ℕ} {K I J : Type}

def beginAt (t : K → Term d I J) (m : K → ℕ) (L M : ℕ) (a : K) :=
  Holding.walk (copies (t a).query.word (m a)) (M+M*L)

def priceWeight (C : ℕ) := targetWeight C + C + 2

def IntegralPrice : Prop :=
  ∀ {d : ℕ} {I J K O P : Type} [Fintype K] [Fintype I] [Fintype J] [Fintype O] [Fintype P]
    (S : Setup) (t : K → Term d I J) (A : K → O → Arc d → ℤ) (U : K → P → Arc d → ℤ)
    (b θ : ℝ) (E M D R : ℕ) (m : K → ℕ),
    let e := beginAt t m S.input M
    Rules S t A U b θ E M D R → b ≤ θ → (∀ a, 1 ≤ m a) →
    (∀ a, repeatBound S.coeff E e * m a ≤ D) →
    E * θ * localSize U (words e) ≤ 2 * (E * gain t m e +
      θ * priceWeight S.coeff * ((E:ℝ) * target A e + size e))

end VASS.Ordinary.Travel.Pricing.Shorten
