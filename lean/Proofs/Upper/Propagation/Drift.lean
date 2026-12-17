import Statements.Propagation
import Proofs.Upper.Dual.Bound

namespace VASS.Linear.Ordered

theorem level_drift : LevelDrift := by
  intro d s a g z A M R hr hm hg hz hd k
  let E := ((d*M : ℕ) : ℝ)*R
  have hE : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _) hr
  have hbase : |evaluate A a - evaluate A (z 0)| ≤ E := by
    rw [← evaluate_sub]
    simpa only [evaluate,Fintype.card_fin,E] using
      (abs_price_sum hm (p := a - z 0) hz)
  have hstep (j : Fin s) : |evaluate A (z j.castSucc) - evaluate A (z j.succ)| ≤ E := by
    have he : |evaluate A (defect z g j)| ≤ E := by
      simpa only [evaluate,Fintype.card_fin,E] using abs_price_sum hm (hd j)
    rwa [defect,evaluate_sub,evaluate_add,hg j,add_zero] at he
  have h (i : Fin (s+1)) :
      |evaluate A a - evaluate A (z i)| ≤ ((i.val:ℝ)+1)*E := by
    induction i using Fin.induction with
    | zero => simpa using hbase
    | succ j ih =>
      rw [← sub_add_sub_cancel (evaluate A a) (evaluate A (z j.castSucc)) (evaluate A (z j.succ))]
      refine (abs_add_le _ _).trans ((add_le_add ih (hstep j)).trans ?_)
      simp only [Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one]
      linarith
  apply (h k).trans
  have hk : (k.val : ℝ)+1 ≤ ((s+1 : ℕ):ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt k.isLt)
  simpa only [E,driftBound,Nat.cast_mul,mul_assoc] using mul_le_mul_of_nonneg_right hk hE

end VASS.Linear.Ordered
