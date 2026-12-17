import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Affine dependence transfers two low-mass cuts to a bound on
their scaled difference on all retained readings. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open scoped BigOperators

variable {d : ℕ} {R T : Finset (Fin d)} {a : Fin d → Fin d → ℝ}
  {A : ℝ} {S : ℕ → Fin d → ℝ}

theorem affine_center (hA : 0 ≤ A)
    (ha : ∀ j ∈ T, ∀ i ∈ R, |a j i| ≤ A)
    (hS : ∀ t, ∀ i ∈ R, 0 ≤ S t i)
    (hmove : ∀ j ∈ T, ∀ t, S t j - S 0 j =
      ∑ i ∈ R, a j i * (S t i - S 0 i)) :
    ∃ b : Fin d → ℝ, ∀ t j, j ∈ T → |S t j - b j| ≤ A * ∑ i ∈ R, S t i := by
  refine ⟨fun j => S 0 j - ∑ i ∈ R, a j i * S 0 i, ?_⟩
  intro t j hj
  have he := hmove j hj t
  simp_rw [mul_sub, Finset.sum_sub_distrib] at he
  rw [show S t j - (S 0 j - ∑ i ∈ R, a j i * S 0 i) =
    ∑ i ∈ R, a j i * S t i by linarith]
  calc
    |∑ i ∈ R, a j i * S t i| ≤ ∑ i ∈ R, |a j i * S t i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ i ∈ R, A * S t i := Finset.sum_le_sum fun i hi => by
      rw [abs_mul, abs_of_nonneg (hS t i hi)]
      exact mul_le_mul (ha j hj i hi) le_rfl (hS t i hi) hA
    _ = A * ∑ i ∈ R, S t i := (Finset.mul_sum ..).symm

theorem affine_oscillation (hA : 0 ≤ A)
    (ha : ∀ j ∈ T, ∀ i ∈ R, |a j i| ≤ A)
    (hS : ∀ t, ∀ i ∈ R, 0 ≤ S t i)
    (hmove : ∀ j ∈ T, ∀ t, S t j - S 0 j =
      ∑ i ∈ R, a j i * (S t i - S 0 i))
    {j : Fin d} {t u : ℕ} {w : ℝ} (hj : j ∈ T) (hw : 0 ≤ w)
    (ht : w * ∑ i ∈ R, S t i ≤ 1) (hu : w * ∑ i ∈ R, S u i ≤ 1) :
    w * |S t j - S u j| ≤ 2 * A := by
  obtain ⟨b, hb⟩ := affine_center hA ha hS hmove
  have he : |S t j - S u j| ≤ A * (∑ i ∈ R, S t i) + A * (∑ i ∈ R, S u i) :=
    (abs_sub_le (S t j) (b j) (S u j)).trans
      (add_le_add (hb t j hj) (by simpa only [abs_sub_comm (b j)] using hb u j hj))
  calc
    w * |S t j - S u j| ≤ w * (A * (∑ i ∈ R, S t i) + A * (∑ i ∈ R, S u i)) :=
      mul_le_mul_of_nonneg_left he hw
    _ = A * (w * ∑ i ∈ R, S t i) + A * (w * ∑ i ∈ R, S u i) := by ring
    _ ≤ 2 * A := by
      have ht' := mul_le_mul_of_nonneg_left ht hA
      have hu' := mul_le_mul_of_nonneg_left hu hA
      linarith

end VASS.Ordinary.Raw.Terminal.Redemption.FL
