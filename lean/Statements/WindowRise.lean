import Statements.ShiftedRise

/-! WA C.8. A window of 2p+3 greedy pieces suffices for the two
rise arguments. In the absence of a positive admissible row
use the minimum price and two successive groups of p increases. -/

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

def Rise (X : Track d I J K O) (s : Span) (P : Finset O) (q x : ℝ) :=
  ∀ i ∈ P, (q+1)*x ≤ (X s.last).price i - (X s.lo).price i

def WindowRise : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]
    (X : Track d I J K O) (G : Layout O) (s : Span) (U P : Finset O) (A : Data)
    (m C B L₀ : ℝ) (φ : ℕ → ℝ) (Λ : Cuts) (n l j p : ℕ),
    Pieces X G s U P A m C B L₀ φ Λ n → C^20 ≤ (p:ℝ) → j = l+p+p+2 → j < n →
    (∃ u : Span, u.inside (Λ.band l (j+1)) ∧ u.good ∧
      ∃ x, L₀ ≤ x ∧ Rise X u P (C^10) x ∧
        (Close X G u U P u.lo x ∨ Close X G u U P u.last x)) ∧
    (X.above s P (-1) → ¬ PositiveShift X G s U P →
      ∃ u : Span, u.inside (Λ.band l (j+1)) ∧ u.good ∧
        ∃ x, L₀ ≤ x ∧ Rise X u P (C^32) x ∧
          Close X G u U P u.lo x ∧ X.finish u P = X.height (Λ.piece j) P)

end VASS.Ordinary.Travel.Pricing
