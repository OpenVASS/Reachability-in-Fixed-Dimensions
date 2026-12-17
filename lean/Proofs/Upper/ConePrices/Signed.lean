import Proofs.Upper.ConePrices.Natural
import Proofs.Upper.Farkas.Dual

namespace VASS.Linear

open Matrix

variable {I J : Type} [Fintype I] [Fintype J] {A : J → I → ℤ} {B M : ℕ}
    {x y z : I → ℝ} {w : I ⊕ I → ℝ} {v : I → ℕ} {s : I → ℤ} {t : ℝ}

namespace Farkas

noncomputable def restore (w : I ⊕ I → ℝ) (i : I) := w (.inl i) - w (.inr i)

omit [Fintype I] in
theorem restore_add (w u : I ⊕ I → ℝ) (a : ℝ) :
    restore (a • w + u) = a • restore w + restore u := by
  funext i
  simp only [restore,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem restore_eval (s : I → ℤ) (w : I ⊕ I → ℝ) :
    evaluate (both s) w = evaluate s (restore w) := by
  unfold evaluate
  rw [Fintype.sum_sum_type,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [both,restore,mul_add,sub_eq_add_neg]

theorem full_test (hm : 1 ≤ M) (ha : Fits M A)
    (hx : ∀ s, ValidPrice A (priceBound (Fintype.card I) (Fintype.card J) M) s →
      0 ≤ evaluate s x)
    (hy : ∀ j, 0 ≤ evaluate (A j) y) : 0 ≤ y ⬝ᵥ x := by
  let w : I ⊕ I → ℝ := Sum.elim (fun i => max (y i) 0) (fun i => max (-y i) 0)
  have hp : 0 ≤ w := by
    rintro (i|i) <;> exact le_max_right _ _
  have he : restore w = y := by
    funext i
    simp only [restore,w,Sum.elim_inl,Sum.elim_inr]
    rcases le_total (y i) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; simp
    rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  let D (j : J) := both (A j)
  have hf : Fits M D := by
    rintro j (i|i)
    · exact ha j i
    · simpa [D,both] using ha j i
  have hw := natural_weak hm hf hp (fun j => by
    rw [show D j = both _ from rfl,restore_eval,he]
    exact hy j)
  rw [← he]
  apply hw.induction (Q := fun u => 0 ≤ restore u ⬝ᵥ x)
  · simp [restore,dotProduct]
  rintro _ u a ⟨v,hv,hk,rfl⟩ hu ha'
  rw [restore_add,add_dotProduct,smul_dotProduct,smul_eq_mul]
  apply add_nonneg _ hu
  apply mul_nonneg ha'
  rw [Fintype.card_sum,← two_mul] at hv
  have hd : ValidPrice A (priceBound (Fintype.card I) (Fintype.card J) M) (diff v) := by
    refine ⟨diff_bounded hv,fun j => ?_⟩
    rw [← read_both]
    exact hk j
  simpa [evaluate,diff,dotProduct,restore] using hx _ hd

end Farkas
end VASS.Linear
