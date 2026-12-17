import Statements.ArbitraryHigh

/-! Theorem C, (C.5). Use the common observation coordinates as
full sites with constant prices. Their stocks may be set identically
to zero. Only the norm of their total change enters the charge. -/

namespace VASS.Ordinary.Travel.Pricing

namespace Common

def rounds (p : ℕ) := Joint.rounds p + (p+1)

noncomputable def bound (m : ℝ) (p : ℕ) := (Joint.bound m p)^(11*(p+1))

end Common

def CommonPrices : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype O] [DecidableEq O]
    (X : Track d I J K O) (G : Layout O) (s : Span) (U P : Finset O) (A : Data) (m : ℝ),
    Rounds d (Fintype.card I) (Fintype.card J) m (Common.rounds A.width) A →
    Runs X G s U A 1 → G.Nested s U →
    P ⊆ G.roots s U → G.fixed s P (fun t => (X t).price) →
    max (-X.cost s) 0 ≤ Common.bound m A.width *
      (X.measure s A.precision + X.discrepancy s (U \ P) + G.sum s (U \ P) +
        ∑ i ∈ P, |s.total fun t => (X t).change i|)

end VASS.Ordinary.Travel.Pricing
