import Proofs.Upper.Family.Read

namespace VASS.Linear.Ordered.Family
open Visits

variable {I X J T : Type} {U : I → Type} {d M : ℕ} {s c : I → ℕ}
    {F : Family I X J T U d s c} {w : X → ℝ} {i : I} {S : Finset I}
    [Fintype X] {R : ℝ} {E : I → ℝ}
    {n : (i : I) → Fin (s i) → Fin (c i) → ℝ}
    {z : (i : I) → Fin (s i+1) → Stock d}

variable {x : X → ℝ}

theorem Same.equations (h : F.Same i w x) (y : Bodies d s c i → ℝ)
    (j : Equations Empty d (s i)) :
    evaluate ((F.part i).equations j) (Sum.elim w y) =
    evaluate ((F.part i).equations j) (Sum.elim x y) := by
  rcases j with j | k | k | ⟨k,l⟩
  · exact Empty.elim j
  · simp only [Visits.equations,eval_sum]
    exact congrArg (· + _) (congrFun h.1 k)
  · simp only [Visits.equations,eval_sum,eval_neg]
    exact congrArg (fun z : ℝ => -z + _) (congrFun h.2.1 k)
  · simp [Visits.equations,eval_sum,eval_empty]

theorem Same.outputs (h : F.Same i w x) (y : Bodies d s c i → ℝ)
    (t : Outputs (U i) (F.part i).active (s i) (c i)) :
    evaluate ((F.part i).outputs t) (Sum.elim w y) =
    evaluate ((F.part i).outputs t) (Sum.elim x y) := by
  rcases t with t | p | ⟨k,l⟩
  · simp only [Visits.outputs,eval_sum,h.2.2 t]
  · simp [Visits.outputs,eval_sum,eval_empty]
  · simp [Visits.outputs,eval_sum,eval_empty]

theorem Same.zero_eqs (h : F.Same i w 0) (j : Equations Empty d (s i)) :
    evaluate ((F.part i).equations j) (Sum.elim w (0 : Bodies d s c i → ℝ)) = 0 := by
  rw [h.equations]
  have he : Sum.elim (0 : X → ℝ) (0 : Bodies d s c i → ℝ) = 0 := by
    funext q;cases q <;> rfl
  rw [he,evaluate_zero]

theorem Same.zero_out (h : F.Same i w 0)
    (t : Outputs (U i) (F.part i).active (s i) (c i)) :
    evaluate ((F.part i).outputs t) (Sum.elim w (0 : Bodies d s c i → ℝ)) = 0 := by
  rw [h.outputs]
  have he : Sum.elim (0 : X → ℝ) (0 : Bodies d s c i → ℝ) = 0 := by
    funext q;cases q <;> rfl
  rw [he,evaluate_zero]

end VASS.Linear.Ordered.Family
