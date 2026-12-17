import Statements.FrozenPrices

/-! WA C.4. A single admissible row interpolates the original
prices up to the stated tolerance at all times. This controls
every path at once after shrinking the private spaces. -/

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L B D E M R p : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z q : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O}

def Data.chargeFactor (A : Data) (S : Shorten.Setup) := 4 * A.factor S + 3

variable [Fintype I] [Fintype O]

def Close (X : Track d I J K O) (G : Layout O) (s : Span) (U P : Finset O) (t : ℕ)
    (δ : ℝ) :=
  ∃ z, Admissible X G s U z ∧ ∀ i ∈ P, |(X t).price i - z t i| ≤ δ

structure Reduced (X : Track d I J K O) (G : Layout O) (s : Span) (U : Finset O)
    (A : Data) (S : Shorten.Setup) (b : ℝ) (F : ℕ → K → Frame I) : Prop where
  runs : Runs (X.refine F) G s U (A.next S) b
  smaller : ∀ t ∈ s.times, ∀ a, (F t a).smaller ((X t).frame a)

def PriceReduction : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype O] [DecidableEq O]
    (X : Track d I J K O) (G : Layout O) (s : Span) (U V : Finset O) (A : Data)
    (S : Shorten.Setup) (D : ℕ) (θ b δ : ℝ),
    Runs X G s U A b → G.Nested s U → V ⊆ U → G.calm s U X.rate δ →
    G.fixed s (U \ V) (fun t => (X t).price) →
    A.level S d (Fintype.card I) (Fintype.card J) D →
    0 ≤ b → 0 ≤ δ → δ ≤ θ → b + A.expense*δ ≤ θ →
    ∃ F, Reduced X G s U A S b F ∧
      (∃ z, Admissible (X.refine F) G s U z ∧ ∀ t ∈ s.times, ∀ i,
        |(X t).price i - z t i| ≤ A.factor S * θ + δ) ∧
      θ * (X.refine F).charge G s U V A.precision ≤
        2*X.cost s + A.chargeFactor S * θ * X.charge G s U V A.precision

end VASS.Ordinary.Travel.Pricing
