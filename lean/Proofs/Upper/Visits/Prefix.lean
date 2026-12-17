import Proofs.Upper.Visits.Counts
import Proofs.Upper.Propagation.Drift

namespace VASS.Linear.Ordered.Visits

variable {X J T : Type} {d s c M : ℕ} {V : Visits X J T d s c}
    [Fintype X] {w : X → ℝ} {n : Fin s → Fin c → ℝ} {z : Fin (s+1) → Stock d} {R : ℝ}

def through {u m : ℕ} (t : ℕ) (b : Fin u → Stock m) (j : Fin u) : Stock m :=
  if j.val < t then b j else 0

theorem through_keep {u m : ℕ} (t : ℕ) (b : Fin u → Stock m) (j : Fin u) :
    through t b j = 0 ∨ through t b j = b j := by
  unfold through;split
  · exact .inr rfl
  · exact .inl rfl

theorem Design.prefix_balance (h : V.Design w n z R) (k l : Fin s) (i : Fin d) :
    |defect (through (k.val+1) z) (V.gain (through k.val n)) l i -
      (if l = k then z k.castSucc i else 0)| ≤ R := by
  rcases lt_trichotomy l.val k.val with hl | hl | hl
  · have hn : l ≠ k := fun e => hl.ne (congrArg Fin.val e)
    simpa [defect,gain,through,hl,Nat.lt_succ_of_lt hl,hn] using h.balances l i
  · have e := Fin.ext hl
    subst l
    simpa [defect,gain,through] using h.nonneg
  · have hn : l ≠ k := fun e => hl.ne (congrArg Fin.val e.symm)
    have hlt : ¬ l.val < k.val+1 := by omega
    simpa [defect,gain,through,hn,not_lt.mpr hl.le,hlt] using h.nonneg

theorem le_allowance (d s M : ℕ) (hr : 0 ≤ R) : R ≤ allowance d s M R :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hr)

theorem Design.prefix_level (h : V.Design w n z R) (hv : V.Valid M)
    {u : X → ℝ} (he : ∀ j, |evaluate (V.L j) u - evaluate (V.level j) (project V.left w)| ≤ R)
    (k : Fin s) (j : J) :
    |evaluate (V.L j) u - evaluate (V.level j) (z k.castSucc)| ≤ allowance d s M R := by
  have hdr := level_drift (project V.left w) (V.gain n) z (V.level j) M R
    h.nonneg (hv.level j) (fun l => hv.kills j _ (gain_mem hv n l))
    h.start h.balances k.castSucc
  rw [← sub_add_sub_cancel _ (evaluate (V.level j) (project V.left w))]
  exact (abs_add_le _ _).trans (add_le_add (he j) hdr)

theorem Design.entry (h : V.Design w n z R) (hv : V.Valid M) (hs : V.Separated w R)
    (k : Fin s) : Sample V.equations V.outputs (pack w n z)
      (liftAt V.frame k (z k.castSucc)) (allowance d s M R) := by
  obtain ⟨u,hu,ha,hb,he⟩ := hs
  refine ⟨_,h.cut hu (through_keep k.val n) (through_keep (k.val+1) z),?_⟩
  rintro (j | i | i | ⟨l,i⟩)
  · rw [outer]
    exact h.prefix_level hv he k j
  · apply le_trans _ (le_allowance _ _ _ h.nonneg)
    rw [Visits.start,ha]
    simpa [through,liftAt,frame,eval_empty] using h.start i
  · apply le_trans _ (le_allowance _ _ _ h.nonneg)
    rw [Visits.finish,hb]
    have ht : ¬ s < k.val+1 := by omega
    simpa [through,ht,liftAt,frame,eval_empty] using h.nonneg
  · rw [balance,eval_frame]
    exact (h.prefix_balance k l i).trans (le_allowance _ _ _ h.nonneg)

end VASS.Linear.Ordered.Visits
