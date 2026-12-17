import Proofs.Upper.Family.Read

namespace VASS.Linear.Ordered.Family
open Visits

variable {I X J T : Type} {U : I → Type} {d M : ℕ} {s c : I → ℕ}
    {F : Family I X J T U d s c} {w : X → ℝ} {i : I} {S : Finset I}
    [Fintype X] {R : ℝ} {E : I → ℝ}
    {n : (i : I) → Fin (s i) → Fin (c i) → ℝ}
    {z : (i : I) → Fin (s i+1) → Stock d}

theorem strict_of_real {W A B : Type} [Fintype W] {L : A → W → ℤ} {O : B → W → ℤ}
    {x : W → ℕ} (h : RealStrict L O (fun q => (x q : ℝ))) : Strict L O x := by
  have e (a : W → ℤ) : evaluate a (fun i => (x i : ℝ)) = (read a x : ℝ) := by
    simp [read,evaluate]
  constructor
  · intro j;have ht := h.2.1 j;rw [e] at ht;exact_mod_cast ht
  · intro t;have ht := h.2.2 t;rw [e] at ht;exact_mod_cast ht

theorem strict_sum {W A B : Type} [Fintype W] {L : A → X ⊕ W → ℤ} {O : B → X ⊕ W → ℤ}
    {x : X → ℕ} {u : W → ℕ}
    (h : RealStrict L O (Sum.elim (fun j => (x j : ℝ)) (fun j => (u j : ℝ)))) :
    Strict L O (Sum.elim x u) := by
  have he : (fun q => ((Sum.elim x u q : ℕ) : ℝ)) =
      Sum.elim (fun j => (x j : ℝ)) (fun j => (u j : ℝ)) := by funext q;cases q <;> rfl
  apply strict_of_real
  rw [he];exact h

variable [DecidableEq I] [Fintype I] {y : (j : I) → Bodies d s c j → ℝ}

variable {b : Bodies d s c i → ℝ}

theorem strict_outer (h : RealStrict (F.attach S i).equations (F.attach S i).outputs
    (Sum.elim (joint w y) b)) : RealStrict (F.attach S i).L (F.attach S i).O (joint w y) := by
  refine ⟨fun p => h.1 (.inl p),fun j => ?_,fun t => ?_⟩
  · simpa only [Visits.equations,eval_sum,eval_empty,add_zero] using h.2.1 (.inl j)
  · simpa only [Visits.outputs,eval_sum,eval_empty,add_zero] using h.2.2 (.inl t)

theorem strict_inner (h : RealStrict (F.attach S i).equations (F.attach S i).outputs
    (Sum.elim (joint w y) b)) :
    RealStrict (F.part i).equations (F.part i).outputs (Sum.elim w b) := by
  refine ⟨?_,?_,?_⟩
  · rintro (x | p)
    · exact h.1 (.inl (.inl x))
    · exact h.1 (.inr p)
  · rintro (j | k | k | ⟨k,l⟩)
    · exact Empty.elim j
    · simpa only [Visits.equations,eval_sum,attach,eval_common] using
        h.2.1 (.inr (.inl k))
    · simpa only [Visits.equations,eval_sum,eval_neg,attach,eval_common] using
        h.2.1 (.inr (.inr (.inl k)))
    · simpa only [Visits.equations,eval_sum,eval_empty,attach] using
        h.2.1 (.inr (.inr (.inr (k,l))))
  · rintro (t | p | ⟨k,l⟩)
    · simpa only [Visits.outputs,eval_sum,eval_empty,add_zero,read_side] using
        h.2.2 (.inl (.inr (.inl t)))
    · simpa only [Visits.outputs,eval_sum,eval_empty] using h.2.2 (.inr (.inl p))
    · simpa only [Visits.outputs,eval_sum,eval_empty] using h.2.2 (.inr (.inr (k,l)))

end VASS.Linear.Ordered.Family
