import Proofs.Upper.Family.Extract

namespace VASS.Linear.Ordered.Family
open Visits

variable {I X J T : Type} {U : I → Type} {d M : ℕ} {s c : I → ℕ}
    {F : Family I X J T U d s c} {w : X → ℝ} {i : I} {S : Finset I}
    [Fintype X] {R : ℝ} {E : I → ℝ}
    {n : (i : I) → Fin (s i) → Fin (c i) → ℝ}
    {z : (i : I) → Fin (s i+1) → Stock d}

variable [DecidableEq I] [Fintype I] {y : (j : I) → Bodies d s c j → ℝ}

theorem success {B : ℕ}
    {v : Inputs (Base X d s c) d (s i) (c i) → ℕ}
    (hs : Strict (F.attach S i).equations (F.attach S i).outputs v)
    (hb : Bounded B v) : F.Solves (insert i S) B := by
  let a (x : X) := v (.inl (.inl x))
  let f (k : I) (q : Bodies d s c k) := v (.inl (.inr ⟨k,q⟩))
  let u (q : Bodies d s c i) := v (.inr q)
  let w' (j : X) : ℝ := a j
  let y' (k : I) (q : Bodies d s c k) : ℝ := f k q
  let u' (q : Bodies d s c i) : ℝ := u q
  have he : (fun q => (v q : ℝ)) = Sum.elim (joint w' y') u' := by
    funext q
    rcases q with (x | ⟨k,p⟩) | p <;> rfl
  have hv := hs.real
  rw [he] at hv
  have ho := strict_outer hv
  refine ⟨a,strict_of_real ?_,fun j => hb _,?_⟩
  · change RealStrict F.L F.mark w'
    refine ⟨fun x => ho.1 (.inl x),fun j => ?_,fun t => ?_⟩
    · rw [← read_exterior (S := S) (i := i) (y := y')];exact ho.2.1 _
    · rw [← read_mark (S := S) (i := i) (y := y')];exact ho.2.2 _
  · intro k hk
    rcases Finset.mem_insert.mp hk with hki | hk
    · subst k
      exact ⟨u,fun q => hb _,strict_sum (strict_inner hv)⟩
    · refine ⟨f k,fun q => hb _,strict_sum ?_⟩
      change RealStrict _ _ (Sum.elim w' (y' k))
      refine ⟨?_,fun j => ?_,fun t => ?_⟩
      · rintro (x | p)
        · exact ho.1 (.inl x)
        · exact ho.1 (.inr ⟨k,p⟩)
      · exact (read_local (F := F) (i := i) (w := w') (y := y') (S := S) ⟨k,hk⟩ j).symm.trans
          (ho.2.1 _)
      · rw [← read_test (F := F) (i := i) (y := y') (S := S) ⟨k,hk⟩ t]
        exact ho.2.2 _

end VASS.Linear.Ordered.Family
