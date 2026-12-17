import Proofs.Upper.Visits.Counts

namespace VASS.Linear.Ordered.Visits

variable {X J T : Type} {d s c M : ℕ} {V : Visits X J T d s c}
    [Fintype X] {w : X → ℝ} {n : Fin s → Fin c → ℝ} {z : Fin (s+1) → Stock d} {R : ℝ}

variable {k l : Fin s}

omit [Fintype X] in
theorem jump_eval (k l : Fin s) (v : Stock d) (j : Equations J d s) :
    evaluate (jump V.frame k l j) v = liftAt V.frame l v j - liftAt V.frame k v j :=
  eval_diff _ _ _

omit [Fintype X] in
theorem eval_single (a : Fin d → ℤ) (i : Fin d) :
    evaluate a (single i) = (a i : ℝ) := by simp [evaluate,single,mul_ite]

theorem internal_effect (h : Next k l) (v : Stock d) :
    ∀ j, evaluate (V.equations j) (pack 0 0 (spot l.castSucc v)) =
      evaluate (jump V.frame k l j) v := by
  have hkl : l.castSucc = k.succ := Fin.ext h
  rintro (j | i | i | ⟨m,i⟩)
  · rw [outer,evaluate_zero,jump_eval]
    exact (sub_self (evaluate (V.level j) v)).symm
  · rw [start,jump_eval]
    simp [project,evaluate_zero,spot,hkl,(Fin.succ_ne_zero k).symm,liftAt,frame,eval_empty]
  · rw [finish,jump_eval]
    simp [project,evaluate_zero,spot,(Fin.castSucc_ne_last l).symm,liftAt,frame,eval_empty]
  · have hm : m.succ = l.castSucc ↔ m = k := by
      rw [hkl];exact (Fin.succ_injective s).eq_iff
    have hm' : m.castSucc = l.castSucc ↔ m = l := (Fin.castSucc_injective s).eq_iff
    rw [balance,jump_eval,eval_frame,eval_frame]
    simp [defect,spot,gain,hm,hm',ite_apply]

theorem internal_probe (h : Next k l) (i : Fin d) :
    Probe V.equations V.outputs (fun j => (jump V.frame k l j i : ℝ)) := by
  have hz := spot_nonneg l.castSucc (single_nonneg i)
  refine ⟨pack 0 0 (spot l.castSucc (single i)),
    pack_nonneg (fun _ => le_rfl) (fun _ _ => le_rfl) hz,
    pack_weak (fun _ _ => le_rfl) hz,?_⟩
  intro j;rw [internal_effect h,eval_single]

theorem Design.change (h : V.Design w n z R) (hkl : Next k l) :
    Sample V.equations V.outputs (pack w n z)
      (fun j => evaluate (jump V.frame k l j) (z l.castSucc)) 0 :=
  sample_of_equal (h.cut (zero_cut h.exterior.1) (fun _ => .inl rfl) (spot_keep l.castSucc z))
    (internal_effect hkl _)

end VASS.Linear.Ordered.Visits
