import Proofs.Upper.PriceFrame.Basis
import Proofs.Upper.ConePrices.Signed

namespace VASS.Linear

open Matrix Finset

variable {I : Type} {B n M : ℕ} {v s : I → ℤ} {g f : I → I → ℤ}
  {x y h : I → ℝ} {P : (I → ℤ) → Prop} {r : ℝ}

open Frame Farkas

variable [Fintype I]

theorem Frame.dual_rows (hg : Fits B g)
    (hf : ∀ v : I → ℤ, (∀ i, (v i).natAbs ≤ box (2*Fintype.card I) (Fintype.card I) B) →
      (∀ j, dot v (g j) = 0) → liftVec v ∈ rows f)
    (hh : ∀ j, evaluate (g j) h = 0) : h ∈ rows f := by
  let w : I ⊕ I → ℝ := Sum.elim (fun i => max (h i) 0) (fun i => max (-h i) 0)
  have hp : 0 ≤ w := by
    rintro (i|i) <;> exact le_max_right _ _
  have he : restore w = h := by
    funext i
    simp only [restore,w,Sum.elim_inl,Sum.elim_inr]
    rcases le_total (h i) 0 with u|u
    · rw [max_eq_right u,max_eq_left (neg_nonneg.mpr u)]; simp
    rw [max_eq_left u,max_eq_right (neg_nonpos.mpr u),sub_zero]
  have hb : Fits B (fun i => both (g i)) := by
    rintro j (i|i)
    · exact hg j i
    · simpa [both] using hg j i
  have hr := (real_rays _ w _ hb).mp ⟨hp,fun j => by rw [restore_eval,he,hh]⟩
  rw [← he]
  apply hr.induction (Q:=fun y => restore y ∈ rows f)
  · exact (show restore (0 : I ⊕ I → ℝ) = 0 from by ext; simp [restore]) ▸
      (rows f).zero_mem
  rintro _ y t ⟨v,hv,hs,_,rfl⟩ hy _
  rw [restore_add]
  apply (rows f).add_mem _ hy
  apply (rows f).smul_mem
  rw [Fintype.card_sum,← two_mul] at hs
  have hm := hf (diff v) (diff_bounded hs) (fun i => (read_both (g i) v).symm.trans (hv i))
  rw [show restore (fun i => (v i : ℝ)) = liftVec (diff v) from by
    funext i; simp [restore,liftVec,diff]]
  exact hm

theorem price_frame : PriceFrame := by
  intro I iI B P hP hb
  obtain ⟨g,hg,hgen⟩ := choose_rows hP
  have bg : Fits B g := fun i => hb _ (hg i)
  let b := box (2*Fintype.card I) (Fintype.card I) B
  let D (v : I → ℤ) := (∀ i, (v i).natAbs ≤ b) ∧ ∀ j, dot v (g j) = 0
  obtain ⟨f,hf,hdual⟩ := choose_rows (P:=D) (by simp [D,dot])
  have he (h) (hh : ∀ j, evaluate (g j) h = 0) : h ∈ rows f :=
    dual_rows bg (fun v hv hk => hdual v ⟨hv,hk⟩) hh
  refine ⟨⟨g,f⟩,?_,hg,fun v hv i => rows_orthogonal (hgen v hv) (hf i).2⟩
  exact ⟨fun i j => (bg i j).trans (Nat.le_add_right _ _),
    fun i j => ((hf i).1 j).trans (Nat.le_add_left _ _),
    fun i j => (hf j).2 i,fun h hh => represent (he h hh)⟩

end VASS.Linear
