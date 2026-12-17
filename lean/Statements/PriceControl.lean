import Statements.HighRoot

/-! WA C.7–C.9. A signed budget for the sum of the new
maxima encodes both the bound on loss and the subdivision.
Summing it over whole trees does not increase its coefficients. -/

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
    {pick : ℕ → Span} {D₀ : Span → Layout O} {α β : ℝ}

def Span.selects (s : Span) (Q : Finset Span) (pick : ℕ → Span) :=
  ∀ t ∈ s.times, pick t ∈ Q ∧ t ∈ (pick t).times

def Layout.paste (pick : ℕ → Span) (D₀ : Span → Layout O) : Layout O :=
  ⟨fun i t => pick t ≠ pick (t+1) ∨ (D₀ (pick t)).cut i t,
    fun i t => (D₀ (pick t)).peak i t⟩

variable [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]

def Budget (X : Track d I J K O) (G : Layout O) (s : Span) (U : Finset O)
    (E : ℕ) (α β : ℝ) :=
  ∃ H, Division X G H s U 1 ∧ H.sum s U ≤ β * (α * X.bill G s U E + X.cost s)

def Control (X : Track d I J K O) (G : Layout O) (s : Span) (U : Finset O)
    (E : ℕ) (C : ℝ) := Budget X G s U E C C

def PriceControl : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]
    (X : Track d I J K O) (G : Layout O) (s : Span) (U : Finset O) (A : Data)
    (b C : ℝ), Runs X G s U A b → 0 < C →
    (∀ Q, s.divides Q →
      (∑ r ∈ Q, X.bill G r U A.precision) = X.bill G s U A.precision →
      (∀ r ∈ Q, Control X G r U A.precision C) → Control X G s U A.precision C) ∧
    (Control X G s U A.precision C →
      -X.cost s ≤ C*X.bill G s U A.precision ∧
      ∃ H, Division X G H s U 1 ∧
        H.sum s U ≤ C*(C*X.bill G s U A.precision + max (X.cost s) 0))

end VASS.Ordinary.Travel.Pricing
