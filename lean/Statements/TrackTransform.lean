import Statements.RootStock

/-! WA C.3, C.5 and C.6. Shifting an admissible row changes only
the shared prices. Suppressing a site also subtracts its price
from the private row. A suppressed site can be activated at a
strict price increase, where its stock is zero. -/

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

def Track.shift (X : Track d I J K O) (z : ℕ → O → ℝ) :
    Track d I J K O := fun t => (X t).shift (z t)

def Track.scale (X : Track d I J K O) (c : ℝ) :
    Track d I J K O := fun t => (X t).scale c

variable [DecidableEq O]

def Track.deduction (X : Track d I J K O) (R₀ : ℕ → Finset O) (t : ℕ) (i : O) :=
  if i ∈ R₀ t then (X t).price i else 0

noncomputable def Track.suppress [Fintype O] (X : Track d I J K O) (R₀ : ℕ → Finset O)
    (c : ℝ) : Track d I J K O := fun t =>
  ((X t).move (-X.deduction R₀ t)).drop (R₀ t) (fun _ => c)

structure Activation (X : Track d I J K O) (G : Layout O) (s : Span)
    (U V : Finset O) (R₀ : ℕ → Finset O) (c δ : ℝ) : Prop where
  subset : V ⊆ U
  covers : ∀ t ∈ s.times, U \ V ⊆ R₀ t
  bound : ∀ t ∈ s.times, ∀ i ∈ R₀ t, |(X t).price i| ≤ δ
  shrinks : ∀ i ∈ U, ∀ t ∈ s.links, ¬G.cut i t → i ∈ R₀ (t+1) → i ∈ R₀ t
  opens : ∀ i ∈ U, ∀ t ∈ s.links, ¬G.cut i t → i ∈ R₀ t → i ∉ R₀ (t+1) →
    (X t).price i < (X (t+1)).price i ∧ c ≤ (X (t+1)).price i

def TrackTransform : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]
    (X : Track d I J K O) (G : Layout O) (s : Span) (U : Finset O) (A : Data)
    (b : ℝ), Runs X G s U A b →
    (∀ z, Admissible X G s U z → Runs (X.shift z) G s U A b ∧
      (X.shift z).cost s = X.cost s ∧ (X.shift z).bill G s U A.precision = X.bill G s U A.precision) ∧
    (∀ c, 0 ≤ c → Runs (X.scale c) G s U A (c*b) ∧
      (X.scale c).cost s = c*X.cost s ∧ (X.scale c).bill G s U A.precision = X.bill G s U A.precision) ∧
    ∀ V R₀ c δ, Activation X G s U V R₀ c δ → 0 ≤ δ →
      Runs (X.suppress R₀ c) G s V A (b+A.expense*δ) ∧
      (X.suppress R₀ c).load s A.precision ≤ X.load s A.precision ∧
      |X.cost s - (X.suppress R₀ c).cost s - X.ends G s U (X.deduction R₀)| ≤
        δ * X.load s A.precision

end VASS.Ordinary.Travel.Pricing
