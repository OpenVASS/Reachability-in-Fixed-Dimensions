import Statements.WindowRise

/-! WA C.8, (C.20) and (C.22). In either case bound the actual
maximum on the last piece by the stock, descendant and cost
bounds on the window. The stock term pays for the overlap. -/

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

def WindowStock : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]
    (X : Track d I J K O) (G : Layout O) (s : Span) (U P : Finset O) (A : Data)
    (m C B L₀ : ℝ) (φ : ℕ → ℝ) (Λ : Cuts) (n l j p : ℕ),
    Pieces X G s U P A m C B L₀ φ Λ n → HighBelow d I J K O A m C U.card →
    X.above s P (-1) → C^20 ≤ (p:ℝ) → j = l+p+p+2 → j < n →
    X.height (Λ.piece j) P ≤ Λ.heights X P l (j+1)/C^28 +
      C^10 * (Λ.bills X G (U \ P) A.precision l (j+1) +
        Λ.costs X G U P A.precision B l (j+1)/L₀)

end VASS.Ordinary.Travel.Pricing
