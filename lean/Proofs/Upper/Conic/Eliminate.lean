import Statements.Conic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Finset.Max

namespace VASS.Linear.Conic

open Finset
variable {I J E : Type} [AddCommGroup E] [Module ℝ E]
  {P Q : E → Prop} {x y : E} {s t : Finset I} {a b : I → ℝ} {v : I → E}

variable [Module.Finite ℝ E]

theorem relation (v : I → E) (hs : Module.finrank ℝ E < s.card) :
    ∃ b : I → ℝ, ∑ i ∈ s, b i • v i = 0 ∧ ∃ i ∈ s, 0 < b i := by
  classical
  have h : ¬LinearIndependent ℝ (fun i : s => v i) := by
    intro hi
    exact hs.not_ge (by simpa using hi.fintype_card_le_finrank)
  obtain ⟨c,hc,i,hi⟩ := Fintype.not_linearIndependent_iff.mp h
  let b := Subtype.val.extend c (0 : I → ℝ)
  have hb (j : s) : b j = c j := Subtype.val_injective.extend_apply _ _ _
  have he : ∑ j ∈ s, b j • v j = 0 := by
    rw [← sum_finset_coe]
    simpa only [hb] using hc
  rcases lt_or_gt_of_ne hi with hl | hg
  · exact ⟨-b,by simp [sum_neg_distrib,he],i,i.2,by simp [hb,hl]⟩
  exact ⟨b,he,i,i.2,by rw [hb];exact hg⟩

omit [Module.Finite ℝ E] in
theorem lower [DecidableEq I] (ha : ∀ i ∈ s, 0 ≤ a i) (hz : ∑ i ∈ s, b i • v i = 0)
    (hp : ∃ i ∈ s, 0 < b i) :
    ∃ i ∈ s, ∃ c : I → ℝ, (∀ j ∈ s.erase i, 0 ≤ c j) ∧
      ∑ j ∈ s.erase i, c j • v j = ∑ j ∈ s, a j • v j := by
  let u := s.filter fun i => 0 < b i
  have hn : u.Nonempty := by
    obtain ⟨k,hk,hb⟩ := hp
    exact ⟨k,mem_filter.mpr ⟨hk,hb⟩⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image u (fun j => a j / b j) hn
  obtain ⟨hs,hb⟩ := mem_filter.mp hi
  let r := a i / b i
  have hr : 0 ≤ r := div_nonneg (ha i hs) hb.le
  have he : a i - r*b i = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hb.ne').symm
  refine ⟨i,hs,fun j => a j - r*b j,?_,?_⟩
  · intro j hj
    have hj' := mem_of_mem_erase hj
    apply sub_nonneg.mpr
    rcases le_or_gt (b j) 0 with hl|hg
    · exact (mul_nonpos_of_nonneg_of_nonpos hr hl).trans (ha j hj')
    exact (le_div_iff₀ hg).mp (hmin j (mem_filter.mpr ⟨hj',hg⟩))
  · have hh := add_sum_erase s (fun j => (a j - r*b j) • v j) hs
    simp only [he,zero_smul,zero_add] at hh
    rw [hh]
    simp only [sub_smul,mul_smul,sum_sub_distrib,← smul_sum,hz,smul_zero,sub_zero]

theorem sparse (s : Finset I) (v : I → E) (a : I → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∃ (t : Finset I) (c : I → ℝ), t ⊆ s ∧ t.card ≤ Module.finrank ℝ E ∧
      (∀ i ∈ t, 0 ≤ c i) ∧ ∑ i ∈ t, c i • v i = ∑ i ∈ s, a i • v i := by
  classical
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    rcases le_or_gt s.card (Module.finrank ℝ E) with h|h
    · exact ⟨s,a,Subset.rfl,h,ha,rfl⟩
    obtain ⟨b,hb,hp⟩ := relation v h
    obtain ⟨i,hi,c,hc,he⟩ := lower ha hb hp
    obtain ⟨t,f,ht,hf,hn,he'⟩ := ih (s.erase i) (erase_ssubset hi) c hc
    exact ⟨t,f,ht.trans (erase_subset ..),hf,hn,he'.trans he⟩

end VASS.Linear.Conic
