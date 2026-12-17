import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! FL (6). The negative-cost bound controls the average positive
part without charging the absolute rounding error term by term. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Finset

variable {Ω : Type} [Fintype Ω]

theorem average_charge {w g f : Ω → ℝ} {P C F G : ℝ}
    (hw : 0 ≤ w) (hone : ∑ ω, w ω = 1) (hC : 0 ≤ C)
    (hloss : ∀ ω, max (-g ω) 0 ≤ C*f ω)
    (hpeaks : ∀ ω, P ≤ 3*C*(f ω+max (g ω) 0))
    (hF : ∑ ω, w ω*f ω ≤ F) (hG : ∑ ω, w ω*g ω ≤ G) :
    P ≤ 3*C*((1+C)*F+G) := by
  have hpos (x : ℝ) : max x 0 = x + max (-x) 0 := by
    by_cases hx : 0 ≤ x
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), add_zero]
    · rw [max_eq_right (le_of_not_ge hx), max_eq_left (neg_nonneg.mpr (le_of_not_ge hx)), add_neg_cancel]
  have hneg : (∑ ω, w ω*max (-g ω) 0) ≤ C*(∑ ω, w ω*f ω) := by
    rw [mul_sum]
    refine sum_le_sum fun ω _ => ?_
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hloss ω) (hw ω)
  have hg' : (∑ ω, w ω*max (g ω) 0) ≤ G+C*F := by
    simp_rw [hpos (g _), mul_add, sum_add_distrib]
    exact add_le_add hG (hneg.trans (mul_le_mul_of_nonneg_left hF hC))
  have hmean : P ≤ 3*C*((∑ ω, w ω*f ω) + ∑ ω, w ω*max (g ω) 0) := by
    calc
      P = ∑ ω, w ω*P := by rw [← sum_mul, hone, one_mul]
      _ ≤ ∑ ω, w ω*(3*C*(f ω+max (g ω) 0)) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpeaks ω) (hw ω)
      _ = _ := by simp only [mul_left_comm (w _), ← mul_sum, mul_add, sum_add_distrib]
  refine hmean.trans (mul_le_mul_of_nonneg_left (le_trans (add_le_add hF hg') ?_)
    (mul_nonneg (by norm_num) hC))
  ring_nf
  exact le_rfl

end VASS.Ordinary.Raw.Terminal.Redemption.FL
