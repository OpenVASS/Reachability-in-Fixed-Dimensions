import Statements.PriceThreshold

/-! WA C.6, (C.13) and (C.14). The constants in the estimate
after a large rise are independent of the rise factor. For positive
prices the estimate applies to any collection of sites whose final
prices exceed a prescribed lower bound. -/

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L D E M p N : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z z' : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O} {G₀ : Layout O} {m R T B q x y w c : ℝ} {Q : Finset Span}
    {C Z L₀ M₀ γ σ : ℝ} {Y₀ : Track d I J K O}
    {a₀ a₁ a₂ g f : ℝ} {u₀ v₀ : O → ℝ}

structure Limits (A : Data) (m C : ℝ) : Prop where
  large : 100 ≤ m
  width : 1 + 2 * (A.width:ℝ) ≤ m
  expense : 2 * (A.expense:ℝ) + 2 ≤ m
  compare : (A.comparison:ℝ) ≤ m
  room : m ≤ C

def PriceRise : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]
    (X : Track d I J K O) (G : Layout O) (s : Span) (U P : Finset O) (A : Data)
    (b m C : ℝ), Limits A m C → HighBelow d I J K O A m C U.card →
    Runs X G s U A b → G.Nested s U → P ⊆ G.roots s U → b ≤ m →
    (∀ q x y : ℝ, m ≤ q → 1 ≤ y → y ≤ x → (∀ i ∈ P, |(X s.lo).price i| ≤ x) →
      (∀ i ∈ P, q*x ≤ (X s.last).price i) →
      q*y*X.finish s P ≤ C^4 * (max (X.cost s) 0 +
        y*X.start s P + q*y*X.bill G s (U \ P) A.precision)) ∧
    (X.above s P 1 →
      (∀ W ⊆ P, ∀ q : ℝ, 1 ≤ q → (∀ i ∈ W, q ≤ (X s.last).price i) →
        q*X.finish s W ≤ C^4 * (max (X.cost s) 0 + q*X.initial G s U P A.precision)) ∧
      ∀ T : ℝ, m ≤ T → (X.low P T s.last).Nonempty →
        -X.cost s ≤ C^2*T*X.initial G s U P A.precision)

end VASS.Ordinary.Travel.Pricing
