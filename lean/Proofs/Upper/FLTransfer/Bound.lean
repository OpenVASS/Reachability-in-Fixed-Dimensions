import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Summation by parts for one price on a consecutive interval of return positions. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Finset

private theorem parts (a b : ℕ) (q z : ℕ → ℝ) (hab : a ≤ b) (hz : z a = 0) :
    (∑ t ∈ Ico a (b + 1), q t * (z (t + 1) - z t)) =
      q b * z (b + 1) - ∑ t ∈ Ico a b, (q (t + 1) - q t) * z (t + 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp [hz]
  | succ b hab ih =>
      rw [sum_Ico_succ_top (by omega), ih, sum_Ico_succ_top hab]
      ring

private theorem price_telescope (a b : ℕ) (p : ℕ → ℝ) (hab : a ≤ b) :
    ∑ t ∈ Ico a b, (p (t + 1) - p t) = p b - p a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
      rw [sum_Ico_succ_top hab, ih]
      ring

/-- The endpoint price and the total price increase control the error separately. -/
theorem transfer_endpoint_bound (a b : ℕ) (S p : ℕ → ℝ) (p₀ weight C : ℝ)
    (hab : a < b) (hw : 0 ≤ weight) (hp : Monotone p)
    (hstock : ∀ t ∈ Icc a b, weight * |S t - S a| ≤ C) :
    |weight * ∑ t ∈ Ico a b, (p t - p₀) * (S (t + 1) - S t)| ≤
      C * (|p (b - 1) - p₀| + (p (b - 1) - p a)) := by
  let z : ℕ → ℝ := fun t => weight * (S t - S a)
  let q : ℕ → ℝ := fun t => p t - p₀
  have hz : z a = 0 := by simp [z]
  have hdiff (t : ℕ) : weight * (q t * (S (t + 1) - S t)) = q t * (z (t + 1) - z t) := by
    dsimp [z]
    ring
  have hcap (t : ℕ) (ht : a ≤ t) (ht' : t ≤ b) : |z t| ≤ C := by
    simpa [z, abs_mul, abs_of_nonneg hw] using hstock t (mem_Icc.mpr ⟨ht, ht'⟩)
  have hq (t : ℕ) : q (t + 1) - q t = p (t + 1) - p t := by
    dsimp [q]
    ring
  have hprice (t : ℕ) : 0 ≤ p (t + 1) - p t := sub_nonneg.mpr (hp (Nat.le_succ t))
  have hidx : b - 1 + 1 = b := by omega
  have hs : weight * ∑ t ∈ Ico a b, (p t - p₀) * (S (t + 1) - S t) =
      q (b - 1) * z b - ∑ t ∈ Ico a (b - 1), (q (t + 1) - q t) * z (t + 1) := by
    rw [mul_sum, sum_congr rfl (fun t _ => hdiff t)]
    simpa only [hidx] using parts a (b - 1) q z (by omega) hz
  rw [hs]
  simp_rw [hq]
  calc
    _ ≤ |q (b - 1) * z b| + |∑ t ∈ Ico a (b - 1), (p (t + 1) - p t) * z (t + 1)| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (q (b - 1) * z b) (-∑ t ∈ Ico a (b - 1), (p (t + 1) - p t) * z (t + 1))
    _ ≤ |q (b - 1)| * C + ∑ t ∈ Ico a (b - 1), (p (t + 1) - p t) * C := by
      rw [abs_mul]
      refine add_le_add (mul_le_mul_of_nonneg_left (hcap b hab.le le_rfl) (abs_nonneg _)) ?_
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht => ?_)
      obtain ⟨hta, htb⟩ := mem_Ico.mp ht
      rw [abs_mul, abs_of_nonneg (hprice t)]
      exact mul_le_mul_of_nonneg_left (hcap (t + 1) (by omega) (by omega)) (hprice t)
    _ = _ := by rw [← sum_mul, price_telescope a (b - 1) p (by omega)]; dsimp [q]; ring

/-- A reference price below all prices on the interval gives a one-sided transfer bound. -/
theorem transfer_bound (a b : ℕ) (S p : ℕ → ℝ) (p₀ weight A δ : ℝ)
    (hab : a ≤ b) (hw : 0 ≤ weight) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hp : Monotone p)
    (hband : ∀ t ∈ Ico a b, 0 ≤ p t - p₀ ∧ p t - p₀ ≤ δ)
    (hstock : ∀ t ∈ Icc a b, weight * |S t - S a| ≤ 2 * A) :
    |weight * ∑ t ∈ Ico a b, (p t - p₀) * (S (t + 1) - S t)| ≤ 4 * A * δ := by
  rcases hab.eq_or_lt with rfl | hlt
  · simpa using mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hA) hδ
  have hfirst := hband a (mem_Ico.mpr ⟨le_rfl, hlt⟩)
  have hlast := hband (b - 1) (mem_Ico.mpr ⟨by omega, by omega⟩)
  calc
    _ ≤ (2 * A) * (|p (b - 1) - p₀| + (p (b - 1) - p a)) :=
      transfer_endpoint_bound a b S p p₀ weight (2 * A) hlt hw hp hstock
    _ ≤ (2 * A) * (2 * δ) := by
      rw [abs_of_nonneg hlast.1]
      exact mul_le_mul_of_nonneg_left (by linarith [hfirst.1, hlast.2]) (mul_nonneg (by norm_num) hA)
    _ = _ := by ring

end VASS.Ordinary.Raw.Terminal.Redemption.FL
