import Statements.PriceControl

/-! WA C.7 and C.10. Drop a collection of slowly varying roots,
use A on the remaining sites, refine the resulting subdivisions
and restore the original sites. For constant observation prices
only the net change on the removed sites enters the bill. -/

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

def Through (d : ℕ) (I J K O : Type) [Fintype I] [Fintype K] [Fintype O]
    [DecidableEq O] (A : Data) (C : ℝ) (N : ℕ) :=
  ∀ {X : Track d I J K O} {G : Layout O} {s : Span} {U : Finset O},
    U.card ≤ N → Runs X G s U A 1 → G.Nested s U → Control X G s U A.precision C

def SlowSite : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]
    (X : Track d I J K O) (G : Layout O) (s : Span) (U P : Finset O) (A : Data)
    (b m C x δ : ℝ) (t : ℕ), Limits A m C → Through d I J K O A C (U \ P).card →
    Runs X G s U A b → G.Nested s U → P ⊆ G.roots s U →
    0 < δ → δ ≤ x → x ≤ C^2*δ → b ≤ x → t ∈ s.times →
    G.calm s P X.rate δ → Close X G s U P t x →
    (∃ H, Division X G H s U δ ∧ H.Nested s U ∧
      X.bill H s U A.precision ≤ C^10 * (X.bill G s U A.precision + max (X.cost s) 0 / x)) ∧
    (G.fixed s P (fun a => (X a).price) →
      let V := U \ P
      let F := X.charge G s U V A.precision
      (-X.cost s) ≤ C^3*x*F ∧
      ∃ H, Division X G H s U δ ∧ H.Nested s U ∧ P ⊆ H.roots s U ∧
        X.charge H s U V A.precision ≤ C^10 * (F + max (X.cost s) 0 / x))

end VASS.Ordinary.Travel.Pricing
