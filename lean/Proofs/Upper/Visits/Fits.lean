import Statements.Visits

namespace VASS.Linear.Ordered.Visits

variable {X J T : Type} {d s c M : ℕ} {V : Visits X J T d s c}
    {w : X → ℝ} {n : Fin s → Fin c → ℝ} {z : Fin (s+1) → Stock d} {R : ℝ}

theorem unit_fit {U : Type} [DecidableEq U] (i j : U) (h : 1 ≤ M) :
    (unitRow i j).natAbs ≤ M := by
  unfold unitRow;split <;> simp [h]

theorem diff_fit {U : Type} [DecidableEq U] (i j k : U) (h : 1 ≤ M) :
    ((unitRow i - unitRow j) k).natAbs ≤ M := by
  rw [Pi.sub_apply]
  unfold unitRow
  split <;> split <;> simp [h]

theorem Valid.eq_fit (hv : V.Valid M) : Fits M V.equations := by
  rintro (j | i | i | ⟨k,i⟩) (x | p | q) <;>
    simp only [Visits.equations,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,
      Pi.neg_apply,Int.natAbs_neg,Int.natAbs_zero,Nat.zero_le]
  · exact hv.equations j x
  · exact hv.left i x
  · exact unit_fit _ _ hv.positive
  · exact hv.right i x
  · exact unit_fit _ _ hv.positive
  · split
    · exact hv.columns _ _ _
    · simp
  · exact diff_fit _ _ _ hv.positive

theorem Valid.out_fit (hv : V.Valid M) : Fits M V.outputs := by
  rintro (t | p | ⟨k,i⟩) (x | u | v) <;>
    simp only [Visits.outputs,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,
      Int.natAbs_zero,Nat.zero_le]
  · exact hv.outputs t x
  · exact unit_fit _ _ hv.positive
  · exact unit_fit _ _ hv.positive

theorem Valid.frame_fit (hv : V.Valid M) (k : Fin s) : Fits M (V.frame k) := by
  rintro (j | i | i | ⟨l,i⟩) u <;> simp only [frame,Pi.zero_apply,Int.natAbs_zero,Nat.zero_le]
  · exact hv.level j u
  · split
    · exact unit_fit _ _ hv.positive
    · simp

end VASS.Linear.Ordered.Visits
