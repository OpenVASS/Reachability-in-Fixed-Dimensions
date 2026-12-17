import Statements.RootRemoval

/-! WA C.5. Charge both stock bounds at each internal cut. A
restricted site that is cut at least once can be paid entirely
by such charges. A site surviving uncut can join the root. -/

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

noncomputable def Span.boundaries (s : Span) (g : ℕ → Prop) (f : ℕ → ℝ) :=
  ∑ t ∈ s.links, if g t then f t + f (t+1) else 0

noncomputable def Track.interior [Fintype I] [Fintype K] [Fintype O]
    (X : Track d I J K O) (G : Layout O) (s : Span) (U : Finset O) (E : ℕ) :=
  X.load s E + ∑ i ∈ U, s.boundaries (G.cut i) (G.peak i)

def InteriorBudget : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype K] [Fintype O]
    (X : Track d I J K O) (G : Layout O) (s : Span) (U : Finset O) (A : Data)
    (b : ℝ) (E : ℕ), Runs X G s U A b →
    (∀ Q, s.divides Q → (∑ r ∈ Q, X.interior G r U E) ≤ 2*X.bill G s U E) ∧
    (∀ r : Span, r.inside s → r.good → ∀ V ⊆ U, G.roots r V = ∅ →
      X.bill G r V E ≤ X.interior G s U E) ∧
    ∀ P ⊆ G.roots s U, ∀ T δ, G.calm s P X.rate T → 0 < δ →
      ∃ g : ℕ → Prop, ((s.parts g).card : ℝ) ≤ 2 + P.card * T / δ ∧
        ∀ r ∈ s.parts g, G.calm r P X.rate δ

end VASS.Ordinary.Travel.Pricing
