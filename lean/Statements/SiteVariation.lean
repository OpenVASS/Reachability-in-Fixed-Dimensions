import Statements.SiteNesting

/-! WA C.3. Refine each site's price variation independently.
The same peak bound can be retained on every new piece. -/

namespace VASS.Ordinary.Travel.Pricing

open Finset Span
open scoped Classical

variable {s r u v : Span} {t a b j n h : ℕ} {z q : ℕ → Prop} {f g : ℕ → ℝ}
  {O : Type} {U V P : Finset O} {G H : Layout O} {i k : O}
  {p : O → ℕ → ℝ} {D R : ℝ}

def Span.rising (s : Span) (z : ℕ → Prop) (f : ℕ → ℝ) :=
  ∀ t ∈ s.links, ¬z t → f t ≤ f (t+1)

def Span.calm (s : Span) (z : ℕ → Prop) (f : ℕ → ℝ) (R : ℝ) :=
  ∀ a ∈ s.times, ∀ t ∈ s.times, label z a = label z t → f a - f t ≤ R

def Layout.calm (G : Layout O) (s : Span) (U : Finset O) (p : O → ℕ → ℝ) (R : ℝ) :=
  ∀ i ∈ U, s.calm (G.cut i) (p i) R

def SiteVariation : Prop :=
  ∀ {O : Type} (s : Span) (U : Finset O) (G : Layout O) (p : O → ℕ → ℝ) (D R : ℝ),
    G.Regular s U → (∀ i ∈ U, s.rising (G.cut i) (p i)) →
    G.calm s U p R → 0 < D →
    ∃ H : Layout O, H.Refines G s U ∧ H.peak = G.peak ∧ H.Regular s U ∧ H.calm s U p D ∧
      H.sum s U ≤ (2 + R/D)*G.sum s U

end VASS.Ordinary.Travel.Pricing
