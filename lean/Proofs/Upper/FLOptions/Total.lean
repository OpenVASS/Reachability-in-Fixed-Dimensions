import Proofs.Upper.FLOptions.Fraction
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

/-- The scaled old charge and the cost of deleting nearly constant
prices have a common bound independent of the number of positions. -/
theorem scaled_total {K : Type} [Fintype K] {s δ A err : ℝ} {d N : ℕ}
    (w c : K → ℝ) (hs : 0 < s) (ha : 0 ≤ A)
    (hw : ∀ k, w k ≤ 1 / s) (hc : ∀ k, 0 ≤ c k)
    (hold : (∑ k, c k) ≤ δ * s)
    (he : |err| ≤ (d : ℝ) * N * (4 * A * δ))
    (hδ : δ ≤ 1) (hn : N * δ ≤ 1) :
    (∑ k, w k * c k) - err ≤ 1 + 4 * d * A := by
  have h₁ : (∑ k, w k * c k) ≤ 1 := by
    calc
      _ ≤ ∑ k, (1 / s) * c k :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hw k) (hc k)
      _ = (1 / s) * ∑ k, c k := (Finset.mul_sum ..).symm
      _ ≤ (1 / s) * (δ * s) := mul_le_mul_of_nonneg_left hold (by positivity)
      _ = δ := by rw [mul_comm δ, ← mul_assoc, div_mul_cancel₀ _ hs.ne', one_mul]
      _ ≤ 1 := hδ
  have h₂ : -err ≤ 4 * d * A := by
    calc
      _ ≤ |err| := neg_le_abs _
      _ ≤ (d : ℝ) * N * (4 * A * δ) := he
      _ = 4 * d * A * (N * δ) := by ring
      _ ≤ 4 * d * A := mul_le_of_le_one_right (by positivity) hn
  rw [sub_eq_add_neg]
  exact add_le_add h₁ h₂

end VASS.Ordinary.Raw.Terminal.Redemption.FL
