import Statements.PriceRise
import Mathlib.Data.Finset.Lattice.Fold

/-! WA C.8–C.9. Tighten selected root bounds to the actual
maximum of the total stock. At the first time count the input,
at every time count the output. All other inputs are covered
by the matching condition on an uncut site. -/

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

noncomputable def Track.height (X : Track d I J K O) (s : Span) (P : Finset O) : ℝ :=
  if h : s.times.Nonempty then
    max (X.start s P) (s.times.sup' h (fun t => stock P (X t).output))
  else 0

def Layout.reset [DecidableEq O] (G : Layout O) (P : Finset O) (M : ℝ) :=
  { G with peak := fun i => if i ∈ P then fun _ => M else G.peak i }

def RootHeight : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]
    (X : Track d I J K O) (G : Layout O) (s : Span) (U P : Finset O) (A : Data)
    (b : ℝ), Runs X G s U A b → P ⊆ G.roots s U →
    let M := X.height s P
    let H := G.reset P M
    (X.start s P = M ∨ ∃ t ∈ s.times, stock P (X t).output = M) ∧
    M ≤ G.sum s P ∧ Runs X H s U A b ∧
    ∀ r : Span, r.inside s → r.good →
      X.height r P ≤ M ∧ X.bill H r U A.precision =
        P.card*M + X.bill G r (U \ P) A.precision

end VASS.Ordinary.Travel.Pricing
