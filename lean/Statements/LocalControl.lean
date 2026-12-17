import Statements.PriceGauge

/-! WA C.7. Choose the loss budget B independently of the number
of terms. A local price cutoff L = C^100 B allows an arbitrarily
large fixed saving relative to L in the summation of C.8. -/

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

structure Margin (A : Data) (m C B L₀ : ℝ) : Prop extends Limits A m C where
  enough : (C^128)^(Loss.exponent (Loss.steps A.width)) ≤ B
  cutoff : L₀ = C^100*B

def Slow (X : Track d I J K O) (s : Span) (P : Finset O) (C : ℝ) (φ : ℕ → ℝ) :=
  ∃ i ∈ P, ∀ a ∈ s.times, ∀ j ∈ s.times, ∀ t ∈ s.times,
    (X a).price i - (X j).price i ≤ φ t / C^2

def LowerRank (d : ℕ) (I J K O : Type) [Fintype I] [Fintype J] [Fintype K] [Fintype O]
    [DecidableEq O] (A : Data) (m C : ℝ) (N k₀ n : ℕ) :=
  ∀ {X : Track d I J K O} {G : Layout O} {s : Span} {U : Finset O} {S : Shorten.Setup},
    Rounds d (Fintype.card I) (Fintype.card J) m n (A.next S) → U.card = N →
    Runs X G s U (A.next S) 1 → G.Nested s U →
    (∀ t ∈ s.times, X.rank G s U U t < k₀) → Control X G s U A.precision C

def LocalControl : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype O] [DecidableEq O]
    (X : Track d I J K O) (G : Layout O) (s r : Span) (U P : Finset O) (A : Data)
    (m C B L₀ : ℝ) (k₀ n : ℕ) (φ : ℕ → ℝ),
    Margin A m C B L₀ → Rounds d (Fintype.card I) (Fintype.card J) m (n+1) A →
    Loss.steps A.width ≤ n → Through d I J K O A C (U.card-1) →
    LowerRank d I J K O A m C U.card k₀ n →
    Runs X G s U A 1 → G.Nested s U → P ⊆ G.roots s U → X.Rank G s U k₀ →
    Gauge X G s U P L₀ φ → r.inside s → r.good → Slow X r P C φ →
    Budget X G r U A.precision B (L₀^3)

end VASS.Ordinary.Travel.Pricing
