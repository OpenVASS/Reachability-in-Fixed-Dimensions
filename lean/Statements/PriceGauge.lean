import Statements.SlowSite

/-! WA C.7–C.9. A price scale at each time, measured using
the distance in the maximum norm from the extendible rows.
A factor two of slack avoids taking nearest points. -/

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

variable [Fintype I] [Fintype O]

structure Gauge (X : Track d I J K O) (G : Layout O) (s : Span) (U P : Finset O)
    (L₀ : ℝ) (φ : ℕ → ℝ) : Prop where
  lower : ∀ t ∈ s.times, L₀ ≤ φ t
  near : ∀ t ∈ s.times, Close X G s U P t (φ t)
  far : ∀ t ∈ s.times, L₀ < φ t → ¬ Close X G s U P t (φ t/2)

def PriceGauge : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype O]
    (X : Track d I J K O) (G : Layout O) (s : Span) (U P : Finset O)
    (L₀ : ℝ), 0 < L₀ → ∃ φ, Gauge X G s U P L₀ φ

end VASS.Ordinary.Travel.Pricing
