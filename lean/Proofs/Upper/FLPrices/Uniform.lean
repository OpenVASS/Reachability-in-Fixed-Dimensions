import Statements.PricePlan
import Proofs.Upper.FLOptions.Size

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Travel Travel.Pricing

/-- A single exponent works for every inventory size. Neither the
precision denominator nor the size of the actual words enters here. -/
theorem query_plans (h : UniformPlans) :
    ∃ e : ℕ, 1 ≤ e ∧ ∀ d P D : ℕ, ∃ C : ℕ,
      C ≤ selectionCost e 3 1 (querySize d P D) ∧
      PricePlan (d+1) (d+1) d (Fintype.card (Tests d P)) (querySize d P D) C := by
  obtain ⟨e,he,plans⟩ := h
  refine ⟨e, he, fun d P D => ?_⟩
  obtain ⟨hL,hd,hJ⟩ := query_sizes d P D
  exact plans _ hL _ _ _ hd ((Nat.le_succ d).trans hd) hJ

end VASS.Ordinary.Raw.Terminal.Redemption.FL
