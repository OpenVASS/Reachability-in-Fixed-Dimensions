import Statements.Protection
import Proofs.Upper.Residual.Theorem

namespace VASS.Ordinary.Travel.Pricing

variable {d L M H R E W D m n q : ℕ} {I J K : Type}
  {t : Term d I J} {b T : ℝ} {w : List (Arc d)}
  {bs cs zs : List (List (Arc d))}

theorem weight_pos (k : ℕ) (he : 1 ≤ E) : 1 ≤ weight k E :=
  Nat.mul_pos (Nat.succ_pos _) he

theorem reserve_bound : ReserveBound := by
  intro K inst E T e hE ht hs hu
  let k := Fintype.card K
  let W : ℝ := weight k E
  have hw : W = ((k:ℝ)+1)*E := by simp [W,weight]
  have hk : (k:ℝ) ≤ W := by
    exact Nat.cast_le.mpr (Nat.le_trans (Nat.le_succ k) (Nat.le_mul_of_pos_right _ hE))
  have hp : 0 < W := Nat.cast_pos.mpr (weight_pos _ hE)
  have hn (a : K) : 0 ≤ T + W * e a := neg_le_iff_add_nonneg'.mp (hu a)
  have eq : (∑ a, (T + W * e a)) = k*T + W*(∑ a, e a) := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  constructor
  · have h := Finset.sum_nonneg (s := Finset.univ) (fun a _ => hn a)
    rw [eq,hw] at h
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)+1 by positivity)
    linarith
  · intro a
    have h := Finset.single_le_sum (f := fun j => T + W * e j)
      (fun j _ => hn j) (Finset.mem_univ a)
    rw [eq] at h
    apply le_of_mul_le_mul_left _ hp
    linarith [mul_le_mul_of_nonneg_right hk ht,mul_le_mul_of_nonneg_left hs hp.le]

end VASS.Ordinary.Travel.Pricing
