import Statements.SiteForest
import Statements.SiteVariation

/-! WA C.1–C.4. A track stores the simultaneous terms and stocks
at each time. Inside one site interval, stocks meet exactly at
cuts and a price can rise only there at zero stock. -/

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

abbrev Track (d : ℕ) (I J K O : Type) := ℕ → Moment d I J K O

variable {s r u v : Span} {t a j n h : ℕ} {d L B D E M R p : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z q : ℕ → O → ℝ}

def Track.rate (X : Track d I J K O) (i : O) (t : ℕ) := (X t).price i

structure Joins (X : Track d I J K O) (i : O) (t : ℕ) : Prop where
  order : (X t).price i ≤ (X (t+1)).price i
  matchStock : (X t).output i = (X (t+1)).input i
  jump : (X t).price i ≠ (X (t+1)).price i → (X t).output i = 0

structure Follows (X : Track d I J K O) (G : Layout O) (s : Span) (U : Finset O) : Prop where
  regular : G.Regular s U
  live : ∀ t ∈ s.times, (X t).live U
  joins : ∀ i ∈ U, ∀ t ∈ s.links, ¬G.cut i t → Joins X i t
  left : ∀ i ∈ U, ∀ t ∈ s.times, (X t).input i ≤ G.peak i t
  right : ∀ i ∈ U, ∀ t ∈ s.times, (X t).output i ≤ G.peak i t

def Layout.fixed (G : Layout O) (s : Span) (U : Finset O) (z : ℕ → O → ℝ) :=
  ∀ i ∈ U, s.steady (G.cut i) (fun t => z t i)

def Layout.starts (G : Layout O) (s : Span) (U : Finset O) (z : ℕ → O → ℝ) :=
  ∀ i ∈ U, ∀ r ∈ s.parts (G.cut i), z r.lo i = 0

def Layout.moves (G : Layout O) (s : Span) (U : Finset O)
    (X : Track d I J K O) (z : ℕ → O → ℝ) :=
  ∀ i ∈ U, ∀ t ∈ s.links, ¬G.cut i t →
    (X t).price i = (X (t+1)).price i → z t i = z (t+1) i

variable [Fintype I] [Fintype O]

structure Runs (X : Track d I J K O) (G : Layout O) (s : Span) (U : Finset O)
    (A : Data) (b : ℝ) : Prop extends Follows X G s U where
  good : s.good
  width : Fintype.card O < A.width
  valid : ∀ t ∈ s.times, (X t).Valid A b

def Admissible (X : Track d I J K O) (G : Layout O) (s : Span) (U : Finset O)
    (z : ℕ → O → ℝ) :=
  G.fixed s U z ∧ ∀ t ∈ s.times, (X t).permits (z t)

variable [Fintype K]

noncomputable def Track.cost (X : Track d I J K O) (s : Span) :=
  s.total (fun t => (X t).cost)

noncomputable def Track.load (X : Track d I J K O) (s : Span) (E : ℕ) :=
  s.total (fun t => (X t).load E)

noncomputable def Track.bill (X : Track d I J K O) (G : Layout O) (s : Span)
    (U : Finset O) (E : ℕ) := X.load s E + G.sum s U

noncomputable def Track.exchange (X : Track d I J K O) (s : Span) (z : ℕ → O → ℝ) :=
  s.total (fun t => z t ⬝ᵥ (X t).change)

noncomputable def Track.ends (X : Track d I J K O) (G : Layout O) (s : Span)
    (U : Finset O) (z : ℕ → O → ℝ) :=
  ∑ i ∈ U, ∑ r ∈ s.parts (G.cut i),
    (z r.last i * (X r.last).output i - z r.lo i * (X r.lo).input i)

def TrackCost : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype K] [Fintype O]
    (X : Track d I J K O) (G : Layout O) (s : Span) (U : Finset O) (A : Data)
    (b δ : ℝ) (z : ℕ → O → ℝ), Runs X G s U A b → 0 ≤ δ →
    (∀ t ∈ s.times, ∀ i, |z t i| ≤ δ) → G.moves s U X z →
    |X.exchange s z - X.ends G s U z| ≤ δ * X.load s A.precision ∧
    |X.ends G s U z| ≤ 2*δ*G.sum s U ∧
    (Admissible X G s U z →
      |X.ends G s U z| ≤
        (Linear.Tree.treeCost A.width 1 A.space * A.width + 1 : ℕ) * δ * X.load s A.precision)

end VASS.Ordinary.Travel.Pricing
