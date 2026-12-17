import Statements.AccountSeams

/-! WA B.1 and E.2. Dated terms with a single common price at
each time. The stock constraints are imposed on V, with the other
coordinates used as common observations. -/

namespace VASS.Ordinary.Travel.Pricing

open Linear Linear.Timeline Finset Matrix Span Shorten
open scoped Classical

variable {d h t a n E M L p k j R : ℕ} {I J K : Type} {A : Data} {b m : ℝ}
    {T : K → Term d I J} {F W : Account I} {date : K → ℕ} {x : K → ℝ}
    {y : I → ℝ} {U V P : Finset I} {i : I} {u : K}

variable [Fintype I] [Fintype K]

structure Dated (F : Account I) (h : ℕ) (date : K → ℕ) (T : K → Term d I J)
    (x : K → ℝ) (A : Data) (b : ℝ) : Prop where
  time : 0 < h
  order : F.Ordered h
  width : Fintype.card I < A.width
  full : 1 ≤ A.space
  floor : 0 ≤ b
  nonneg : 0 ≤ x
  dates : ∀ a, date a < h ∨ x a = 0
  ready : ∀ a, (T a).query.Ready A.entry
  limited : ∀ a, Limited (T a).query.graph (T a).map A.entry
  guards : ∀ a, (T a).query.guard.card ≤ A.counters
  small : ∀ a, (T a).query.Small A.size
  prices : ∀ a, x a ≠ 0 → (T a).price = F.rate (date a)
  test : ∀ a, x a ≠ 0 → (T a).Ready A.entry A.power b

def Balanced (F : Account I) (h : ℕ) (date : K → ℕ) (T : K → Term d I J)
    (x : K → ℝ) (V : Finset I) :=
  ∀ t < h, ∀ i ∈ V, F.output t i =
    F.input t i + ∑ a, if date a = t then x a * changeOf (T a) i else 0

def DatedPrices : Prop :=
  ∀ {d : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]
    (F : Account I) (h : ℕ) (date : K → ℕ) (T : K → Term d I J) (x : K → ℝ)
    (A : Data) (m b : ℝ), Dated F h date T x A b →
    Rounds d (Fintype.card I) (Fintype.card J) m (Common.rounds A.width) A →
    (b ≤ m → Balanced F h date T x univ → (∀ i, 1 ≤ F.rate 0 i) →
      -(x ⬝ᵥ costs T) ≤ Joint.bound m A.width *
        ((∑ i, F.input 0 i) + F.charge h + (x ⬝ᵥ lengths T) / A.precision)) ∧
    (b = 1 → ∀ (P : Finset I) (y : I → ℝ),
      F.Capped h y → Balanced F h date T x (univ \ P) →
      (∀ i ∈ P, ∀ t, t+1 < h → F.rate t i = F.rate (t+1) i) →
      -(x ⬝ᵥ costs T) ≤ Common.bound m A.width *
        ((x ⬝ᵥ lengths T) / A.precision +
          (∑ i ∈ univ \ P, ∑ t ∈ range (h-1), F.seam t i) +
          (∑ i ∈ univ \ P, y i) + ∑ i ∈ P, |∑ a, x a * changeOf (T a) i|))

end VASS.Ordinary.Travel.Pricing
