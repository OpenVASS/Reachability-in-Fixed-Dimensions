import Proofs.Upper.Family.Same
import Proofs.Upper.Family.Approximation

namespace VASS.Linear.Ordered.Family
open Visits

variable {I X J T : Type} {U : I → Type} {d M : ℕ} {s c : I → ℕ}
    {F : Family I X J T U d s c} {w : X → ℝ} {i : I} {S : Finset I}
    [Fintype X] {R : ℝ} {E : I → ℝ}
    {n : (i : I) → Fin (s i) → Fin (c i) → ℝ}
    {z : (i : I) → Fin (s i+1) → Stock d}

variable [DecidableEq I] [Fintype I] {y : (j : I) → Bodies d s c j → ℝ}

theorem Design.separate (h : F.Design w n z R E) (hs : F.Separate w R)
    (hne : i ∉ S) (hi : ∀ j ∈ S, E j ≤ E i) :
    (F.attach S i).Separated (joint w (bundle n z)) (R + E i) := by
  classical
  obtain ⟨u,hu,hp,hl,hr,he,ho⟩ := hs i
  let b (k : I) : Bodies d s c k → ℝ := if F.Same k u w then bundle n z k else 0
  have hb (k : ↥S) :
      (F.Same k.val u w ∧ b k.val = bundle n z k.val) ∨
      (F.Same k.val u 0 ∧ b k.val = 0) := by
    by_cases hk : F.Same k.val u w
    · exact .inl ⟨hk,if_pos hk⟩
    · exact .inr ⟨(ho k.val (fun e => hne (e ▸ k.property))).resolve_left hk,if_neg hk⟩
  refine ⟨joint u b,?_,?_,?_,?_⟩
  · constructor
    · rintro (x | ⟨k,p⟩)
      · exact hu.1 x
      · change 0 ≤ b k p ∧ b k p ≤ bundle n z k p
        unfold b;split <;> simp [h.body_nonneg]
    · rintro (t | t | ⟨k,t⟩)
      · rw [read_mark,read_mark];exact hu.2 t
      · rw [read_side,read_side];exact hp.2 t
      · rw [read_test,read_test]
        rcases hb k with ⟨hh,hk⟩ | ⟨hh,hk⟩
        · right;rw [hk,hh.outputs]
        · left;rw [hk];exact hh.zero_out _
  · rw [read_left,read_left];exact hl
  · rw [read_right];exact hr
  · rw [read_left]
    rintro (j | ⟨k,j⟩)
    · rw [read_exterior]
      exact (he j).trans (h.le_sum i)
    · rw [read_local]
      have he' : (F.attach S i).level (.inr ⟨k,j⟩) = 0 := rfl
      rw [he',eval_empty,sub_zero]
      rcases hb k with ⟨hh,hk⟩ | ⟨hh,hk⟩
      · rw [hk,hh.equations]
        exact ((h.local_approx k.val).2.1 j).trans
          ((hi k.val k.property).trans (h.le_total i))
      · rw [hk,hh.zero_eqs,abs_zero]
        exact h.nonneg.trans (h.le_sum i)

end VASS.Linear.Ordered.Family
