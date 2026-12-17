import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! FL §3.1. Freeze the removed price coordinates, transferring their
constant part to the retained basis rows. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Finset
open scoped Classical

variable {d : ℕ} {R D T : Finset (Fin d)} {a : Fin d → Fin d → ℝ}
    {p : ℕ → Fin d → ℝ} {p₀ : Fin d → ℝ} {t u : ℕ} {i : Fin d}

noncomputable def removedPrices (R D T : Finset (Fin d)) (a : Fin d → Fin d → ℝ)
    (p : ℕ → Fin d → ℝ) (p₀ : Fin d → ℝ) (t : ℕ) (i : Fin d) : ℝ :=
  (if i ∈ D then p t i else 0) + (if i ∈ R then ∑ j ∈ T \ D, p₀ j * a j i else 0)

theorem removedPrices_mono (hp : Monotone p) : Monotone (removedPrices R D T a p p₀) := by
  intro s t h i
  unfold removedPrices
  by_cases hi : i ∈ D
  · simp only [if_pos hi]
    exact add_le_add_left (hp h i) _
  · simp only [if_neg hi,le_refl]

theorem removedPrices_diff (hi : i ∈ D) :
    removedPrices R D T a p p₀ t i - removedPrices R D T a p p₀ u i = p t i - p u i := by
  simp [removedPrices, hi]

theorem removedPrices_off (hr : R ⊆ D) (hi : i ∉ D) : removedPrices R D T a p p₀ t i = 0 := by
  have hiR : i ∉ R := fun h => hi (hr h)
  simp [removedPrices, hi, hiR]

private theorem sum_mask (D : Finset (Fin d)) (f v : Fin d → ℝ) :
    (∑ i, (if i ∈ D then f i else 0) * v i) = ∑ i ∈ D, f i * v i := by
  simp only [ite_mul, zero_mul]
  rw [← sum_filter]
  simp

theorem removedPrices_pairing (ht : D ⊆ T) {v : Fin d → ℝ}
    (hrecover : ∀ j ∈ T, v j = ∑ i ∈ R, a j i * v i) :
    (∑ i, removedPrices R D T a p p₀ t i * v i) =
      (∑ i ∈ T, p t i * v i) - ∑ j ∈ T \ D, (p t j - p₀ j) * v j := by
  have ha : (∑ i ∈ R, (∑ j ∈ T \ D, p₀ j * a j i) * v i) =
      ∑ j ∈ T \ D, p₀ j * v j := by
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [hrecover j (mem_sdiff.mp hj).1, mul_sum]
    exact sum_congr rfl fun i _ => mul_assoc _ _ _
  simp only [removedPrices, add_mul, sum_add_distrib, sum_mask, ha]
  simp only [sub_mul, sum_sub_distrib]
  linarith only [sum_sdiff (f := fun j => p t j * v j) ht]

theorem removedPrices_pairing_lower (ht : D ⊆ T) {v : Fin d → ℝ} {δ B : ℝ}
    (hrecover : ∀ j ∈ T, v j = ∑ i ∈ R, a j i * v i)
    (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hp : ∀ j ∈ T \ D, |p t j - p₀ j| ≤ δ) (hv : ∀ j ∈ T \ D, |v j| ≤ B) :
    (∑ i ∈ T, p t i * v i) - (d : ℝ) * δ * B ≤ ∑ i, removedPrices R D T a p p₀ t i * v i := by
  rw [removedPrices_pairing ht hrecover]
  apply sub_le_sub_left
  calc
    ∑ j ∈ T \ D, (p t j - p₀ j) * v j ≤ ∑ _ ∈ T \ D, δ * B := by
      apply sum_le_sum
      intro j hj
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul (hp j hj) (hv j hj) (abs_nonneg _) hδ
    _ = ((T \ D).card : ℝ) * (δ * B) := by simp [nsmul_eq_mul]
    _ ≤ (d : ℝ) * (δ * B) := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((T \ D).card_le_univ.trans (Fintype.card_fin _).le)) (mul_nonneg hδ hB)
    _ = (d : ℝ) * δ * B := (mul_assoc _ _ _).symm

end VASS.Ordinary.Raw.Terminal.Redemption.FL
