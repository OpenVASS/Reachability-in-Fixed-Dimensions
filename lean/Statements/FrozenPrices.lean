import Statements.TrackRows

/-! WA C.4. The set V consists of the sites charged by stock
bounds. The other sites have constant prices within each period
and are charged only their absolute net changes. -/

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L B D E M R p : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z q : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O}

noncomputable def Track.move [Fintype O] (X : Track d I J K O) (z : ℕ → O → ℝ) :
    Track d I J K O := fun t => (X t).move (z t)

variable [Fintype I] [Fintype K] [Fintype O]

noncomputable def Track.discrepancy (X : Track d I J K O) (s : Span) (V : Finset O) :=
  ∑ i ∈ V, s.total fun t => (X t).fault i

noncomputable def Track.charge [DecidableEq O] (X : Track d I J K O) (G : Layout O)
    (s : Span) (U V : Finset O) (E : ℕ) :=
  X.measure s E + X.discrepancy s V + G.sum s V + X.net G s (U \ V)

structure Frozen (X : Track d I J K O) (G : Layout O)
    (s : Span) (U V : Finset O) (A : Data) (b δ : ℝ) (z : ℕ → O → ℝ) : Prop where
  zero : ∀ t ∈ s.times, ∀ i ∉ V, z t i = 0
  small : ∀ t ∈ s.times, ∀ i, |z t i| ≤ δ
  moves : G.moves s U X z
  starts : G.starts s U z
  sign : ∀ t ∈ s.times, ∀ i ∈ U, z t i ≤ 0
  fixed : G.fixed s U (fun t => (X.move z t).price)
  runs : Runs (X.move z) G s U A (b + A.expense * δ)
  cost : (X.move z).cost s ≤ X.cost s + δ * X.discrepancy s V

def FrozenPrices : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]
    (X : Track d I J K O) (G : Layout O) (s : Span) (U V : Finset O) (A : Data)
    (b δ : ℝ), Runs X G s U A b → V ⊆ U → 0 ≤ δ → G.calm s U X.rate δ →
    G.fixed s (U \ V) (fun t => (X t).price) →
      (∃ z, Frozen X G s U V A b δ z) ∧
      X.net G s U + X.measure s A.precision ≤ 2*X.charge G s U V A.precision ∧
      X.charge G s U U A.precision = X.bill G s U A.precision

end VASS.Ordinary.Travel.Pricing
