import Statements.JointPrices

/-! WA Theorem C, (C.3) and (C.4). The root estimate uses the
initial stock on the root instead of its maximum. -/

namespace VASS.Ordinary.Travel.Pricing

def ArbitraryHigh : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype O] [DecidableEq O]
    (X : Track d I J K O) (G : Layout O) (s : Span) (U : Finset O) (A : Data)
    (m : ℝ), Rounds d (Fintype.card I) (Fintype.card J) m (Joint.rounds A.width) A →
    G.Nested s U →
    let C := (Joint.bound m A.width)^4
    (Runs X G s U A 1 →
      max (-X.cost s) 0 ≤ C * X.bill G s U A.precision ∧
      ∃ H, Division X G H s U 1 ∧
        H.sum s U ≤ C * (X.bill G s U A.precision + max (X.cost s) 0)) ∧
    (∀ (b : ℝ) (P : Finset O), b ≤ m → Runs X G s U A b → P ⊆ G.roots s U →
      X.above s P 1 →
      max (-X.cost s) 0 ≤ C * X.initial G s U P A.precision ∧
      X.finish s P ≤ C * (X.initial G s U P A.precision + max (X.cost s) 0))

end VASS.Ordinary.Travel.Pricing
