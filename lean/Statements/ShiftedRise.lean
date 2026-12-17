import Statements.TrackReversal

/-! WA C.8. Large rises can be used in either direction after
subtracting an admissible row at the nearer endpoint. -/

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
    {φ : ℕ → ℝ} {k₀ : ℕ} {g₀ : ℕ → Prop}
    {Λ : Cuts} {l u₁ l₁ j₁ j₂ : ℕ} {ok : Span → Prop}
    {α β ω : ℝ} {u₂ n₀ j₀ j₃ : ℕ} {χ ψ : ℕ → ℝ}

def ShiftedRise : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]
    (X : Track d I J K O) (G : Layout O) (s : Span) (U P : Finset O) (A : Data)
    (b m C q x y : ℝ), Limits A m C → HighBelow d I J K O A m C U.card →
    Runs X G s U A b → G.Nested s U → P ⊆ G.roots s U → b ≤ m →
    m ≤ q → 1 ≤ y → y ≤ x →
    (∀ i ∈ P, (q+1)*x ≤ (X s.last).price i - (X s.lo).price i) →
    (Close X G s U P s.lo x →
      q*y*X.finish s P ≤ C^4*(max (X.cost s) 0 +
        y*X.start s P + q*y*X.bill G s (U \ P) A.precision)) ∧
    (Close X G s U P s.last x →
      q*y*X.start s P ≤ C^4*(max (X.cost s) 0 +
        y*X.finish s P + q*y*X.bill G s (U \ P) A.precision))

end VASS.Ordinary.Travel.Pricing
