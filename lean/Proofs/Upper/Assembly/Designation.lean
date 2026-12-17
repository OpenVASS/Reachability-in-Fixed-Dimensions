import Proofs.Upper.Assembly.Fit

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Finset

noncomputable section

variable {d h l r N M S T Q D P R W : ℕ}

namespace Assembly

open scoped Classical

variable {A : Assembly d h} {i j : Fin h} {b : Bool} {x y : A.X → ℝ}
variable {K : ℕ} {j' : Fin (h+1)} {n : (i : Fin h) → Fin (A.size i) → Fin (A.width i) → ℝ}
    {z : (i : Fin h) → Fin (A.size i+1) → Stock d} {E : Fin h → ℝ}

theorem eval_read {α : Type} [Fintype α] (a : α → ℤ) (x : α → ℕ) :
    evaluate a (fun i => (x i : ℝ)) = (read a x : ℝ) := by simp [evaluate,Linear.read]

theorem port_old (A : Assembly d h) (i : Fin h) (b : Bool) :
    A.designated ∘ A.port i b = fun k => (A.original (A.port i b k) : ℝ) := by
  cases b <;> rfl

theorem Size.small (ha : A.Size K R) : SmallReadings (rhs R K) A.row A.original := by
  rintro (⟨j,r⟩|⟨i,k⟩)
  · rw [row,gather_read]
    exact ha.relations _ _
  · rw [row,minus_read,gather_read,gather_read]
    exact ha.across _ _

theorem designated_eq (A : Assembly d h) (j : A.Rows) :
    evaluate (A.row j) A.designated = (read (A.row j) A.original : ℝ) := by
  rcases j with ⟨j,r⟩|⟨i,k⟩
  · rw [local_eq,row,gather_read]
    exact eval_read _ (A.gap j).old
  · rw [across,port_old,port_old,row,minus_read,gather_read,gather_read,Int.cast_sub]
    exact congrArg₂ (·-·) (eval_read _ _) (eval_read _ _)

theorem Size.abs_eq (ha : A.Size K R) (j : A.Rows) :
    |evaluate (A.row j) A.designated| ≤ (rhs R K : ℝ) := by
  rw [designated_eq,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact Nat.cast_le.mpr (ha.small _)

theorem Data.nonneg (hd : A.Data n z E) : ∀ x, 0 ≤ A.designated x := by
  rintro (⟨j,r⟩|⟨i,b,k⟩)
  · exact Nat.cast_nonneg _
  · exact hd.old i b k

theorem design (ha : A.Size K R) (hd : A.Data n z E) :
    A.system.Design A.designated n z (rhs R K) E := by
  refine ⟨Nat.cast_nonneg _,hd.nonneg,ha.abs_eq,fun t => ?_,fun i => ?_⟩
  · change 0 ≤ evaluate (A.mark t) A.designated
    rw [mark_eq]
    exact hd.nonneg _
  · refine ⟨hd.positive i,⟨hd.nonneg,(fun j => nomatch j),?_⟩,hd.counts i,hd.stocks i,
      fun k => ?_,fun k => ?_,hd.balance i⟩
    · rintro ⟨b,j⟩
      change -E i ≤ evaluate (A.check i ⟨b,j⟩) A.designated
      rw [check_eq]
      exact hd.side i b j
    · change |Visits.project (A.endRow i false) A.designated k - _| ≤ _
      rw [end_eq]
      exact hd.start _ _
    · change |_ - Visits.project (A.endRow i true) A.designated k| ≤ _
      rw [end_eq]
      exact hd.finish _ _

theorem ready_rule : ReadyRule := by
  intro d h A K R n z E ha hl hd
  have hh := cut_rule A hl.space hl.init
  have hk := cubic ha.pos
  refine ⟨ha.extent,ha.exponent,fun j => (ha.small j).trans ?_,valid ha hl,hh.1,
    hh.2 _ hd.nonneg _ (Nat.cast_nonneg _) ha.abs_eq,design ha hd⟩
  exact Nat.pow_le_pow_right (by decide) (by omega : R+K ≤ R+envelope K)


end Assembly
end
end VASS.Ordinary.Raw.Terminal
