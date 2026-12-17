import Statements.PriceReduction
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! WA C.2 and C.4. Work on the dual side. The space of extendible
price rows on the path is the annihilator of the balanced change
space there. Off-path entries are free. Thus the path rank is its
codimension, and closeness only tests entries on the path. -/

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L B D E M R p : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z q : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O}
    {y w : O → ℝ} {m : ℕ}

variable [Fintype I] [Fintype O]

noncomputable def Track.rows (X : Track d I J K O) (G : Layout O) (s : Span)
    (U P : Finset O) (t : ℕ) : Submodule ℝ (O → ℝ) :=
  Submodule.span ℝ { y | ∃ z, Admissible X G s U z ∧ ∀ i ∈ P, z t i = y i }

noncomputable def Track.rank (X : Track d I J K O) (G : Layout O) (s : Span)
    (U P : Finset O) (t : ℕ) : ℕ :=
  Fintype.card O - Module.finrank ℝ (X.rows G s U P t)

def Track.Rank (X : Track d I J K O) (G : Layout O) (s : Span)
    (U : Finset O) (n : ℕ) := ∀ t ∈ s.times, X.rank G s U U t ≤ n

def Data.rateFactor (A : Data) (S : Shorten.Setup) :=
  A.factor S * (A.expense + 1) + 1

def PathRank : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype O] [DecidableEq O]
    (X : Track d I J K O) (G H : Layout O) (s r : Span) (U V : Finset O) (A : Data)
    (S : Shorten.Setup) (D : ℕ) (b δ : ℝ),
    Runs X G s U A b → r.inside s → r.good → H.Refines G r U → H.peak = G.peak →
    H.Nested r U → V ⊆ U → H.calm r U X.rate δ →
    H.fixed r (U \ V) (fun t => (X t).price) →
    A.level S d (Fintype.card I) (Fintype.card J) D → 0 ≤ b → b ≤ δ → 0 < δ →
    ∃ F, Reduced X H r U A S b F ∧
      (X.refine F).charge H r U V A.precision ≤
        A.chargeFactor S * X.charge H r U V A.precision + 2*max (X.cost r) 0 / δ ∧
      ∀ t ∈ r.times, ∀ P ⊆ U,
        (X.refine F).rank H r U P t ≤ X.rank G s U P t ∧
        (¬ Close X G s U P t (A.rateFactor S * δ) →
          (X.refine F).rank H r U P t < X.rank G s U P t)

end VASS.Ordinary.Travel.Pricing
