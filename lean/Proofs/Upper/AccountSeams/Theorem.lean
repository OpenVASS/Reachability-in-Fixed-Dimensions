import Proofs.Upper.AccountSeams.Hold

namespace VASS.Linear.Timeline

open Finset

variable {I K : Type} {F W : Account I} {t h : ℕ} {i : I} {y : I → ℝ}
    {date : K → ℕ} {c : K → I → ℝ} {x : K → ℝ}

namespace Account

theorem Ordered.error (hf : F.Ordered h) (hh : 0 < h) (i : I) :
    (∑ t ∈ range h, |(F.stitch h).output t i - (F.stitch h).input t i -
      (F.output t i - F.input t i)|) ≤ ∑ t ∈ range (h-1), F.seam t i := by
  let a t := |F.hold h t i - F.output t i|
  let b t := |(F.stitch h).input t i - F.input t i|
  have hb : b 0 = 0 := by
    change |F.input 0 i - F.input 0 i| = 0
    simp
  have ha : a (h-1) = 0 := by
    simp [a,hold,Nat.sub_add_cancel hh]
  calc
    _ ≤ ∑ t ∈ range h, (a t + b t) := by
      refine sum_le_sum fun t _ => ?_
      rw [show (F.stitch h).output t i - (F.stitch h).input t i - (F.output t i - F.input t i) =
        (F.hold h t i - F.output t i) - ((F.stitch h).input t i - F.input t i) by
          change F.hold h t i - _ - _ = _
          ring]
      exact abs_sub _ _
    _ = (∑ t ∈ range (h-1), a t) + ∑ t ∈ range (h-1), b (t+1) := by
      rw [sum_add_distrib]
      have h₁ := sum_range_succ a (h-1)
      have h₂ := sum_range_succ' b (h-1)
      rw [Nat.sub_add_cancel hh,ha,add_zero] at h₁
      rw [Nat.sub_add_cancel hh,hb,add_zero] at h₂
      rw [h₁,h₂]
    _ = _ := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun t ht => hf.seam_eq (by have := mem_range.mp ht; omega) i

theorem Ordered.joined (hf : F.Ordered h) (hh : 0 < h) : (F.stitch h).Joined F h := by
  refine ⟨hf.stitch,rfl,rfl,fun _ _ => rfl,?_,fun _ => hf.cap,hf.error hh⟩
  intro t ht i he
  exact if_pos (show t+1 < h ∧ F.rate t i ≠ F.rate (t+1) i from ⟨ht,he⟩)

end Account

theorem account_seams : AccountSeams := fun _ _ hh hf => ⟨_,hf.joined hh⟩

end VASS.Linear.Timeline
