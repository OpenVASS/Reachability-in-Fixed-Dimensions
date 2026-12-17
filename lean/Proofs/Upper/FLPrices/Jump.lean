import Proofs.Upper.FLScaling.Stretches

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL.Scaling

open Finset Linear Linear.Ordered Linear.Ledger Linear.Selection
open scoped Classical

variable {d n B a b : ℕ} {W : Stretches d} {offset : Fin d → ℝ} {X : Scaling n}
  {D : Finset (Fin d)} {p q : ℕ → Fin d → ℝ} {C Γ : ℝ}

/-- The old dual jump charge pays for every shared link after stock scaling.
The new prices need to preserve increments only on retained sites. -/
theorem Placement.jump_bound (h : X.Placement W D a b C)
    (g : Geometry W B offset) (hav : Available W D a b)
    (hm : Monotone p)
    (hq : ∀ t ∈ range (n-1), X.shared t → ∀ i ∈ D, q (t+1) i - q t i ≤ p (t+1) i - p t i)
    (hold : (∑ t ∈ range (n-1), ∑ i ∈ W.tests,
      (p (t+1) i - p t i) * W.stock (t+1) i) ≤ Γ) :
    (∑ t ∈ range (n-1), if X.shared t then
      ∑ i, (q (t+1) i - q t i) * X.output D W.stock t i else 0) ≤ Γ/W.scale := by
  refine le_trans ?_ (div_le_div_of_nonneg_right hold g.positive.le)
  rw [div_eq_mul_inv, sum_mul]
  apply sum_le_sum
  intro t ht
  have hpos (i) (hi : i ∈ W.tests) : 0 ≤ (p (t+1) i - p t i) * W.stock (t+1) i :=
    mul_nonneg (sub_nonneg.mpr (hm (Nat.le_succ t) i)) (g.paid _ _ hi)
  by_cases hs : X.shared t
  · rw [if_pos hs]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg hav.subset (fun i hi _ => hpos i hi))
      (inv_nonneg.mpr g.positive.le))
    rw [sum_mul, ← sum_subset (f := fun i => (q (t+1) i - q t i) * X.output D W.stock t i)
      (subset_univ D) (by
      intro i _ hi
      simp [output,hi])]
    apply sum_le_sum
    intro i hi
    have hz := g.paid (t+1) i (hav.subset hi)
    have hw := h.weight_le (t := t) g.positive
    simp only [output, if_pos hi]
    refine (mul_le_mul_of_nonneg_right (hq t ht hs i hi) (mul_nonneg hw.1 hz)).trans ?_
    rw [mul_comm (X.weight t), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hw.2) (hpos i (hav.subset hi))
  · rw [if_neg hs]
    exact mul_nonneg (sum_nonneg hpos) (inv_nonneg.mpr g.positive.le)

end VASS.Ordinary.Raw.Terminal.Redemption.FL.Scaling
