import Statements.DeletionPotential

/-! WA D.3–D.6. Prepare one shortening call for each possible number
of permanent conversions. The observation row budget stays fixed.
The table does not depend on the original word lengths or prices. -/

namespace VASS.Ordinary.Travel.Pricing.Shorten

variable {d : ℕ} {I J K O P : Type}

structure Setup where
  counters : ℕ
  rows : ℕ
  input : ℕ
  removal : ℕ
  coeff : ℕ
  groups : ℕ → ℕ
  height : ℕ → ℕ
  step : ℕ → ℕ

structure Setup.Valid (S : Setup) (d j n : ℕ) : Prop where
  positive : 1 ≤ S.input
  slots : n ≤ S.rows
  peaks : n * S.removal ≤ S.coeff
  shorten : ∀ i, i ≤ n → Shortening d S.counters S.rows ((S.groups i+1)*S.input)
    (S.step i) (S.height i)
  bound : ∀ i, i ≤ n → (S.groups i+1)*S.step i ≤ S.removal
  monotone : ∀ i, i < n → S.groups i ≤ S.groups (i+1)
  advance : ∀ i, i < n → lowSize d S.input (S.height i) j ≤ S.groups (i+1)

def Setup.Tests (S : Setup) (d n E M D R : ℕ) :=
  D ≤ R ∧ ∀ i, i < n →
    testPower d S.input (S.height i) (D*M) (4*weight n E) D ≤ R

variable [Fintype K] [Fintype I] [Fintype J] [Fintype O] [Fintype P]

def stage (e : K → Holding d) := Fintype.card K - activeCount e

structure Rules (S : Setup) (t : K → Term d I J)
    (A : K → O → Arc d → ℤ) (U : K → P → Arc d → ℤ)
    (b θ : ℝ) (E M D R : ℕ) : Prop where
  valid : S.Valid d (Fintype.card J) (Fintype.card K)
  tests : S.Tests d (Fintype.card K) E M D R
  rows : Fintype.card O + Fintype.card K * Fintype.card J ≤ S.rows
  ready : ∀ a, (t a).Ready S.input R b
  counters : ∀ a, (t a).query.guard.card ≤ S.counters
  small : ∀ a, (t a).query.Small M
  limited : ∀ a, Limited (t a).query.graph (A a) S.input
  static : Static t A U S.removal S.coeff θ
  floor : 0 ≤ b
  rate : 0 ≤ θ
  precision : 1 ≤ E

structure Held (S : Setup) (t : K → Term d I J) (b T : ℝ) (E D : ℕ)
    (m : K → ℕ) (e : K → Holding d) : Prop where
  count : ∀ a, 1 ≤ m a ∧ m a ≤ D
  safe : ∀ a, (e a).Covered (t a) b T (S.groups (stage e))
    (weight (Fintype.card K) E) D (m a)
  total : gain t m e + b * size e ≤ T

def StageStep : Prop :=
  ∀ {d : ℕ} {I J K O P : Type} [Fintype K] [Fintype I] [Fintype J] [Fintype O] [Fintype P]
    (S : Setup) (t : K → Term d I J) (A : K → O → Arc d → ℤ) (U : K → P → Arc d → ℤ)
    (b θ T : ℝ) (E M D R : ℕ) (m : K → ℕ) (e : K → Holding d),
    Rules S t A U b θ E M D R → 0 ≤ T → Held S t b T E D m e →
    S.coeff * (target A e + peaks e) < size e →
    ∃ y, Held S t b T E D m y ∧ gain t m y ≤ gain t m e ∧
      potential t A U S.coeff θ m y ≤ potential t A U S.coeff θ m e ∧
      peaks y + S.coeff * size y ≤ peaks e + S.coeff * size e ∧
      (size y < size e ∨ (size y = size e ∧ activeCount y < activeCount e))

end VASS.Ordinary.Travel.Pricing.Shorten
