import Statements.TrackCost

/-! Applying WA Lemma D simultaneously to every time of a finite
forest. An observation with no stock is charged just its absolute
imbalance over the interval on which it is constant. -/

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L B D E M R p : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z q : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}

def Data.next (A : Data) (S : Shorten.Setup) :=
  { A with space := nextSpace A.width A.entry S }

def Data.factor (A : Data) (S : Shorten.Setup) := constant A.width A.entry S

def Track.refine (X : Track d I J K O) (F : ℕ → K → Frame I) : Track d I J K O :=
  fun t => (X t).refine (F t)

variable [Fintype I] [Fintype O]

structure Refinement (X : Track d I J K O) (s : Span) (F : ℕ → K → Frame I)
    (q : ℕ → O → ℝ) (B : ℕ) (δ : ℝ) : Prop where
  valid : ∀ t ∈ s.times, ∀ a, (F t a).Valid B
  smaller : ∀ t ∈ s.times, ∀ a, (F t a).smaller ((X t).frame a)
  agree : ∀ t ∈ s.times, ∀ a, Agree ((X t).term a) (F t a) ((X t).copy a) (q t)
  bound : ∀ t ∈ s.times, ∀ i, |q t i| ≤ δ

variable [Fintype K]

noncomputable def Track.deviation (X : Track d I J K O) (s : Span) :=
  s.total fun t => ∑ a, (X t).weight a * ((X t).frame a).error (changeOf ((X t).term a))

noncomputable def Track.measure (X : Track d I J K O) (s : Span) (E : ℕ) :=
  s.total (fun t => (X t).wear E)

noncomputable def Track.net (X : Track d I J K O) (G : Layout O) (s : Span) (U : Finset O) :=
  ∑ i ∈ U, ∑ r ∈ s.parts (G.cut i), |r.total fun t => (X t).change i|

def TrackRows : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype O]
    (X : Track d I J K O) (G : Layout O) (s : Span) (U : Finset O) (A : Data)
    (S : Shorten.Setup) (D : ℕ) (θ b : ℝ),
    Runs X G s U A b → G.Nested s U → G.fixed s U (fun t => (X t).price) →
    A.level S d (Fintype.card I) (Fintype.card J) D → 0 ≤ b → b ≤ θ →
    ∃ F q, G.fixed s U q ∧ Refinement X s F q (A.next S).space (A.factor S*θ) ∧
      θ * (X.refine F).deviation s ≤ 2*(X.cost s +
        A.factor S*θ*(X.net G s U + X.measure s A.precision))

end VASS.Ordinary.Travel.Pricing
