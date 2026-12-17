import Statements.PathRank

/-! WA C.2, (C.7) and C.8, (C.19). The root consists of selected
sites with no internal cut. The bill on its complement still
includes all supply, drain and private error charges. -/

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

def Data.extension (A : Data) :=
  Tree.treeCost A.width A.width (A.width * (1 * A.space) + 1) + 1

def Data.comparison (A : Data) :=
  (Tree.treeCost A.width 1 A.space * A.width + 3) * A.extension

noncomputable def pairing (P : Finset O) (y w : O → ℝ) := ∑ i ∈ P, y i * w i

noncomputable def stock (P : Finset O) (w : O → ℝ) := ∑ i ∈ P, w i

noncomputable def Track.start (X : Track d I J K O) (s : Span) (P : Finset O) :=
  stock P (X s.lo).input

noncomputable def Track.finish (X : Track d I J K O) (s : Span) (P : Finset O) :=
  stock P (X s.last).output

variable [Fintype I] [Fintype O]

def PositiveShift (X : Track d I J K O) (G : Layout O) (s : Span)
    (U P : Finset O) := ∃ z, Admissible X G s U z ∧ ∀ i ∈ P, 1 ≤ z s.lo i

def RootStock : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]
    (X : Track d I J K O) (G : Layout O) (s : Span) (U P : Finset O) (A : Data)
    (b : ℝ), Runs X G s U A b → G.Nested s U → P ⊆ G.roots s U →
    (∀ y ∈ X.rows G s U P s.lo, (∀ i ∈ P, |y i| ≤ 1) →
      ∀ r : Span, r.inside s → r.good →
        |pairing P y (X r.last).output - pairing P y (X r.lo).input| ≤
          A.comparison * X.bill G r (U \ P) A.precision) ∧
    (PositiveShift X G s U P → ∀ r : Span, r.inside s → r.good →
      X.finish r P ≤ A.comparison * (X.start r P + X.bill G r (U \ P) A.precision) ∧
      X.start r P ≤ A.comparison * (X.finish r P + X.bill G r (U \ P) A.precision))

end VASS.Ordinary.Travel.Pricing
