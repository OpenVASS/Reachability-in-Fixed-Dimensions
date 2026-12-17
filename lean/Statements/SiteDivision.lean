import Statements.InteriorBudget

/-! WA C.5, C.7 and C.10. A subdivision may lower a peak bound
as long as it still covers both stocks at every time. Descendants
can be subdivided and nested under prescribed uncut sites. -/

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L B D E M R p : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z q : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O}
    {y w : O → ℝ} {m : ℕ}
    {l u' : O → ℝ} {c : ℝ}
    {R₀ : ℕ → Finset O} {T : ℝ}
    {g : ℕ → Prop} {f : ℕ → ℝ} {Q : Finset Span}
    {G₀ : Layout O}

structure Backs (X : Track d I J K O) (G : Layout O) (s : Span)
    (U : Finset O) : Prop where
  regular : G.Regular s U
  left : ∀ i ∈ U, ∀ t ∈ s.times, (X t).input i ≤ G.peak i t
  right : ∀ i ∈ U, ∀ t ∈ s.times, (X t).output i ≤ G.peak i t

structure Division (X : Track d I J K O) (G H : Layout O) (s : Span)
    (U : Finset O) (δ : ℝ) : Prop extends Backs X H s U where
  refines : H.Refines G s U
  calm : H.calm s U X.rate δ

def SiteDivision : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype O] [DecidableEq O]
    (X : Track d I J K O) (G : Layout O) (s : Span) (U P : Finset O) (A : Data)
    (b T δ : ℝ), Runs X G s U A b → P ⊆ G.roots s U →
    G.calm s P X.rate δ → 0 ≤ T → 0 < δ →
    ∀ H, Division X G H s (U \ P) T →
      ∃ H', Division X G H' s U δ ∧ H'.Nested s U ∧ P ⊆ H'.roots s U ∧
        H'.sum s P = G.sum s P ∧
        H'.sum s (U \ P) ≤ (1+2*U.card:ℝ)*(2+T/δ)*H.sum s (U \ P)

end VASS.Ordinary.Travel.Pricing
