import Proofs.Upper.Propagation.Scale

namespace VASS.Linear.Ordered

variable {d s : ℕ}

def prefixGains (g : Fin s → Stock d) : Fin (s+1) → Stock d :=
  Fin.induction (motive := fun _ => Stock d) 0 (fun i prev => prev + g i)

theorem prefix_zero (g : Fin s → Stock d) : prefixGains g 0 = 0 := by
  simp [prefixGains]

theorem prefix_succ (g : Fin s → Stock d) (k : Fin s) :
    prefixGains g k.succ = prefixGains g k.castSucc + g k := by
  simp [prefixGains]

theorem prefix_mem (g : Fin s → Stock d) (H : Submodule ℝ (Stock d))
    (h : ∀ j, g j ∈ H) (k : Fin (s+1)) : prefixGains g k ∈ H := by
  induction k using Fin.induction with
  | zero => rw [prefix_zero];exact H.zero_mem
  | succ i ih => rw [prefix_succ];exact H.add_mem ih (h i)

theorem one_defect : OneDefect := by
  intro d s H D a b g k hs ha hb hab hg
  let base (i : Fin (s+1)) := if i.val ≤ k.val then a else b
  let offset (i : Fin (s+1)) := if i.val ≤ k.val then prefixGains g i else
    prefixGains g i - prefixGains g (Fin.last s)
  have hbase (i) : Available D (base i) := by unfold base;split <;> assumption
  have hoff (i) : offset i ∈ H := by
    unfold offset;split
    · exact prefix_mem _ H hg _
    · exact H.sub_mem (prefix_mem _ H hg _) (prefix_mem _ H hg _)
  obtain ⟨t,ht,hz⟩ := make_positive hs base offset hbase hoff
  let z (i) := t • base i + offset i
  refine ⟨t,z,ht,?_,?_,hz,?_,?_⟩
  · simp [z,base,offset,prefix_zero]
  · simp [z,base,offset,not_le.mpr k.isLt]
  · have he : defect z g k = t • (a-b) + prefixGains g (Fin.last s) := by
      simp [defect,z,base,offset,prefix_succ,smul_sub]
      abel
    rw [he]
    exact H.add_mem (H.smul_mem _ hab) (prefix_mem _ H hg _)
  · intro j hj
    rcases lt_or_gt_of_ne (show j.val ≠ k.val from fun e => hj (Fin.ext e)) with hl | hl
    · simp [defect,z,base,offset,hl.le,Nat.succ_le_of_lt hl,prefix_succ,add_assoc]
    · simp [defect,z,base,offset,not_le.mpr hl,not_le.mpr (Nat.lt_succ_of_lt hl),prefix_succ]
      abel

end VASS.Linear.Ordered
