import Statements.FaceGrowth
import Proofs.Upper.ShiftOpening.Section
import Proofs.Upper.OmitTests.Mass

/-! A bounded representative can be taken in the original silent space.
The sufficient tests determine every other retained coordinate. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r u v w : List (Stock d)}
variable {K : Space d} {W S : Finset (Fin d)} {L t : ℕ} {B : ℝ} {b : Stock d}


theorem Sufficient.determines (h : Sufficient K S R) : Determines K S R := by
  intro x hx y hy he i hi
  have hv := h (x-y) (K.sub_mem hx hy)
    (fun j hj => by simp [he j hj]) i hi
  have hw := h (y-x) (K.sub_mem hy hx)
    (fun j hj => by simp [he j hj]) i hi
  exact le_antisymm (sub_nonneg.mp hw) (sub_nonneg.mp hv)

theorem small_section (hs : SmallSpace H L) (hx : x ∈ silentSpace H W)
    (hb : 0 ≤ B) (hh : ∀ i ∈ S, |x i| ≤ B) :
    ∃ y ∈ silentSpace H W, (∀ i ∈ S, x i = y i) ∧
      ∀ i, |y i| ≤ (Shift.cost d L 1 : ℝ) * B := by
  rcases hb.eq_or_lt with e | e
  · subst B
    refine ⟨0,Submodule.zero_mem _,fun _ hi => abs_nonpos_iff.mp (hh _ hi),?_⟩
    simp
  let u := B⁻¹ • x
  have hu : u ∈ silentSpace H W := Submodule.smul_mem _ _ hx
  have hm : ∀ j ∈ W ∪ S, |u j| ≤ ((1 : ℕ) : ℝ) := by
    intro j hj
    rw [Nat.cast_one]
    rcases Finset.mem_union.mp hj with hw | hr
    · simp [hu.2 _ hw]
    · rw [show u j = B⁻¹ * x j by rfl,abs_mul,abs_inv,abs_of_pos e,inv_mul_eq_div]
      exact (div_le_one e).mpr (hh j hr)
  obtain ⟨z,hz,he,hh⟩ := Shift.section_of_small hs hu.1 hm
  have hzu (j) (hj : j ∈ W ∪ S) : z j = u j := by
    simpa [mask_apply,hj] using congrFun he j
  have hz' : z ∈ silentSpace H W := ⟨hz,fun j hj =>
    (hzu j (Finset.mem_union_left _ hj)).trans (hu.2 j hj)⟩
  refine ⟨B • z,Submodule.smul_mem _ _ hz',?_,?_⟩
  · intro i hi
    rw [Pi.smul_apply,hzu i (Finset.mem_union_right _ hi)]
    simp only [u,Pi.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ e.ne']
  · intro i
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos e,mul_comm]
    exact mul_le_mul_of_nonneg_right (hh i) e.le

theorem mass_exit (h : S ⊆ T) (x : Stock d) (p : List (Stock d)) :
    mass S (x+p.sum) ≤ mass S x + travel T p := by
  rw [mass_add]
  apply add_le_add le_rfl
  apply (mass_le (y := expense p) (fun i _ => (le_abs_self _).trans (abs_sum p i))).trans
  exact mass_mono h (fun i _ => expense_nonneg p i)

end VASS.Ordinary.Raw.Terminal.Redemption
