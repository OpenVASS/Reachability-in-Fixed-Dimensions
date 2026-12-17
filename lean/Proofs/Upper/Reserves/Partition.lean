import Proofs.Upper.Reserves.Mask
import Proofs.Upper.Visits.Values

namespace VASS.Linear.Ordered.Family
open Visits

variable {I X J T : Type} {U : I → Type} {d M : ℕ} {s c : I → ℕ}
    {F : Family I X J T U d s c} {w : X → ℝ} {i : I} {S : Finset I}
    [Fintype X] {R : ℝ} {E : I → ℝ}
    {n : (i : I) → Fin (s i) → Fin (c i) → ℝ}
    {z : (i : I) → Fin (s i+1) → Stock d}

variable {p : X → Bool}

theorem Whole.left_half (h : F.Whole p true i) (x : X → ℝ) : F.Same i (keep p x) x :=
  ⟨funext fun k => (h.1 k).left x,funext fun k => (h.2.1 k).left x,fun t => (h.2.2 t).left x⟩

theorem Whole.right_half (h : F.Whole p false i) (x : X → ℝ) : F.Same i (keep p x) 0 :=
  ⟨funext fun k => ((h.1 k).right x).trans (evaluate_zero _).symm,
    funext fun k => ((h.2.1 k).right x).trans (evaluate_zero _).symm,
    fun t => ((h.2.2 t).right x).trans (evaluate_zero _).symm⟩

theorem cut_from_partition : CutFromPartition := by
  intro I X J T U _ d s c F w R hp hr hw he i
  obtain ⟨p,hm,hs,hl,hy,hj,ho⟩ := hp i
  refine ⟨keep p w,mask_cut hm hw,mask_cut hs hw,funext fun k => (hl k).left w,
    funext fun k => (hy k).right w,?_,?_⟩
  · intro j
    rcases hj j with ⟨h₀,hb⟩ | hc
    · rw [h₀,eval_empty,sub_zero]
      rcases hb with h | h
      · rw [h.left];exact he j
      · rw [h.right,abs_zero];exact hr
    · rw [cross _ _ w hl hc,sub_self,abs_zero];exact hr
  · intro j hji
    rcases ho j hji with h | h
    · exact .inl (h.left_half w)
    · exact .inr (h.right_half w)

end VASS.Linear.Ordered.Family
