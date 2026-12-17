import Statements.FLPricesRecords
import Mathlib.Data.Real.Archimedean

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL.PriceRecords

open Finset Travel Travel.Pricing

variable {d dQuery n : ℕ} {J K : Type} [Fintype K] {s : ℝ}
  {r : PriceRecords d dQuery n J K}

theorem scaled_sum_le (hscale : ∀ t < n, r.scale t ≤ 1/s)
    (w : K → ℝ) (hw : 0 ≤ w) :
    (∑ t ∈ range n, r.scale t * ∑ k, if (r.time k : ℕ) = t then w k else 0) ≤
      (∑ k, w k)/s := by
  simp_rw [mul_sum]
  rw [sum_comm, div_eq_mul_inv, sum_mul]
  apply sum_le_sum
  intro k _
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_range, (r.time k).isLt, if_true]
  rw [mul_comm (r.scale _)]
  exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hscale _ (r.time k).isLt) (hw k)

open Matrix in
theorem cost_by_word (r : PriceRecords d dQuery n J K) :
    (∑ t ∈ range n, r.scale t * r.costAt t) =
      ∑ k, r.scale (r.time k) * r.multiplicity k *
        (r.price (r.time k) ⬝ᵥ readings (r.map k) (r.query k).word + r.offset k) := by
  simp_rw [costAt, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_range, (r.time k).isLt, if_true, mul_assoc]

theorem length_budget {E : ℕ} (hs : 0 < s) (hscale : ∀ t < n, r.scale t ≤ 1/s)
    (hw : 0 ≤ r.multiplicity) (he : 0 < E)
    (hl : (∑ k, r.multiplicity k * (r.query k).word.length) ≤ E*s) :
    (∑ t ∈ range n, r.scale t*r.lengthAt t/E) ≤ 1 := by
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv, div_le_iff₀ (Nat.cast_pos.mpr he), one_mul]
  exact (scaled_sum_le hscale (fun k => r.multiplicity k * (r.query k).word.length)
    (fun k => mul_nonneg (hw k) (Nat.cast_nonneg _))).trans ((div_le_iff₀ hs).mpr hl)

theorem exists_precision (r : PriceRecords d dQuery n J K) (hs : 0 < s) :
    ∃ E : ℕ, 0 < E ∧ (∑ k, r.multiplicity k * (r.query k).word.length) ≤ E*s := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((∑ k, r.multiplicity k * (r.query k).word.length)/s)
  exact ⟨m+1, Nat.succ_pos _, (div_le_iff₀ hs).mp
    (hm.le.trans (Nat.cast_le.mpr (Nat.le_succ m)))⟩

end VASS.Ordinary.Raw.Terminal.Redemption.FL.PriceRecords
