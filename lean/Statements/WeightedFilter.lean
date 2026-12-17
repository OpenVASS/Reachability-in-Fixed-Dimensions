import Statements.PriceFilter

/-! A single price certificate controls all fractional
subfamilies of the chosen plan. In particular the fractions
may be selected after the plan and prices are known. -/

namespace VASS.Linear.Timeline

variable {I J K : Type} {n : ℕ}

def Quote.Weighted [Fintype I] [Fintype J] [Fintype K]
    (q : Quote I J) (v : K → Step n I J) (x : K → ℝ) (B δ : ℝ) :=
  ∀ y : K → ℝ, 0 ≤ y → y ≤ x →
    3*B/4 * ∑ k, y k * (v k).cost ≤ (∑ k, y k * q.profit (v k)) + B * δ^2

def WeightedFilter : Prop :=
  ∀ {n : ℕ} {I J : Type} [Fintype I] [Fintype J] (P : Job n I J) (B δ : ℝ),
    1 ≤ B → 0 < δ → B * ((n:ℝ)+1) * δ ≤ 1 →
    (∀ z, P.legal z → z.Bounded B) → Solvable P →
    ∃ (K : Type) (_ : Fintype K) (v : K → Step n I J) (x : K → ℝ), Plan P v x ∧
      ∀ {D : Type} [Fintype D] (w : D → Step n I J), (∀ j, P.legal (w j)) →
        ∃ q : Quote I J, (∀ j, q.profit (w j) ≤ 2*B*(w j).cost) ∧
          q.jumps P v x ≤ δ ∧ q.Weighted v x B δ

end VASS.Linear.Timeline
