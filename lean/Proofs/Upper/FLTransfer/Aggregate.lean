import Proofs.Upper.FLTransfer.Bound

/-! FL §3.1. The aggregate charge uses the number of weighted intervals
and removed coordinates. It is independent of their lengths. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Finset

theorem aggregate_bound {d : ℕ} (n N : ℕ) (M : Finset (Fin d)) (S p : ℕ → Fin d → ℝ)
    (p₀ : Fin d → ℝ) (W : ℕ → ℝ) (A δ : ℝ) (J : Finset ℕ)
    (l r : ℕ → ℕ) (w : ℕ → ℝ) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hJ : J.card ≤ N)
    (hdecomp : ∀ f : ℕ → ℝ, ∑ t ∈ range n, W t * f t =
      ∑ i ∈ J, w i * ∑ t ∈ Ico (l i) (r i), f t)
    (hlr : ∀ i ∈ J, l i ≤ r i) (hw : ∀ i ∈ J, 0 ≤ w i)
    (hp : ∀ i ∈ J, ∀ j ∈ M, Monotone (fun t => p t j))
    (hband : ∀ i ∈ J, ∀ j ∈ M, ∀ t ∈ Ico (l i) (r i),
      0 ≤ p t j - p₀ j ∧ p t j - p₀ j ≤ δ)
    (hstock : ∀ i ∈ J, ∀ j ∈ M, ∀ t ∈ Icc (l i) (r i),
      w i * |S t j - S (l i) j| ≤ 2 * A) :
    |∑ j ∈ M, ∑ t ∈ range n, W t * ((p t j - p₀ j) * (S (t + 1) j - S t j))| ≤
      (d : ℝ) * (N : ℝ) * (4 * A * δ) := by
  let error (j : Fin d) (t : ℕ) := (p t j - p₀ j) * (S (t + 1) j - S t j)
  change |∑ j ∈ M, ∑ t ∈ range n, W t * error j t| ≤ _
  have hC : 0 ≤ 4 * A * δ := mul_nonneg (mul_nonneg (by norm_num) hA) hδ
  have hcoord (j : Fin d) (hj : j ∈ M) :
      |∑ t ∈ range n, W t * error j t| ≤ (N : ℝ) * (4 * A * δ) := by
    rw [hdecomp (error j)]
    calc
      _ ≤ ∑ i ∈ J, |w i * ∑ t ∈ Ico (l i) (r i), error j t| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ J, 4 * A * δ := by
        apply sum_le_sum
        intro i hi
        exact transfer_bound (l i) (r i) (fun t => S t j) (fun t => p t j)
          (p₀ j) (w i) A δ (hlr i hi) (hw i hi) hA hδ (hp i hi j hj)
          (hband i hi j hj) (hstock i hi j hj)
      _ = (J.card : ℝ) * (4 * A * δ) := by simp [nsmul_eq_mul]
      _ ≤ (N : ℝ) * (4 * A * δ) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hJ) hC
  have hM : M.card ≤ d := M.card_le_univ.trans (Fintype.card_fin _).le
  calc
    _ ≤ ∑ j ∈ M, |∑ t ∈ range n, W t * error j t| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ M, (N : ℝ) * (4 * A * δ) := sum_le_sum hcoord
    _ = (M.card : ℝ) * ((N : ℝ) * (4 * A * δ)) := by simp [nsmul_eq_mul]
    _ ≤ (d : ℝ) * ((N : ℝ) * (4 * A * δ)) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hM) (mul_nonneg (Nat.cast_nonneg _) hC)
    _ = (d : ℝ) * (N : ℝ) * (4 * A * δ) := (mul_assoc _ _ _).symm

end VASS.Ordinary.Raw.Terminal.Redemption.FL
