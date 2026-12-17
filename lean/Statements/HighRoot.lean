import Statements.RootHeight

/-! WA C.9. The loss assertion of A through N sites at unit floor,
together with H on strictly fewer sites, gives H through N sites
at floor m. The coefficient is independent of the initial prices. -/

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

variable [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]

def LossThrough (d : ℕ) (I J K O : Type) [Fintype I] [Fintype K] [Fintype O]
    [DecidableEq O] (A : Data) (C : ℝ) (N : ℕ) :=
  ∀ {X : Track d I J K O} {G : Layout O} {s : Span} {U : Finset O},
    U.card ≤ N → Runs X G s U A 1 → G.Nested s U →
    -X.cost s ≤ C * X.bill G s U A.precision

def HighRoot : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]
    (A : Data) (m C : ℝ) (N : ℕ), Limits A m C →
    LossThrough d I J K O A C N → HighBelow d I J K O A m C N →
    HighBelow d I J K O A m (C^24) (N+1)

end VASS.Ordinary.Travel.Pricing
