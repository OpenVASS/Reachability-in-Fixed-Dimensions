import Statements.StockSum

/-! WA C.9. The step for A with arbitrary starting prices.
Split before a minimizing time, keeping that time in the right
part. The last prices strictly to its left are bounded above
after centering, which is enough for the reversed part. -/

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

def GeneralStart : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype O] [DecidableEq O]
    (X : Track d I J K O) (G : Layout O) (s : Span) (U P : Finset O) (A : Data)
    (m C B L₀ : ℝ) (k₀ n : ℕ), Margin A m C B L₀ →
    Rounds d (Fintype.card I) (Fintype.card J) m (n+1) A → Loss.steps A.width ≤ n →
    Through d I J K O A C (U.card-1) → HighBelow d I J K O A m C U.card →
    LowerRank d I J K O A m C U.card k₀ n →
    LowerDepth d I J K O A C U.card k₀ (U \ P).card →
    Runs X G s U A 1 → G.Nested s U → P ⊆ G.roots s U → P.Nonempty →
    X.Rank G s U k₀ → Control X G s U A.precision (L₀^200)

end VASS.Ordinary.Travel.Pricing
