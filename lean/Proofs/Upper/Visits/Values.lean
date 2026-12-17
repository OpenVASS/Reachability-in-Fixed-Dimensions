import Statements.Visits
import Proofs.Upper.Dual.Bound

namespace VASS.Linear.Ordered.Visits

variable {X J T : Type} {d s c M : ℕ} {V : Visits X J T d s c}
    [Fintype X] {w : X → ℝ} {n : Fin s → Fin c → ℝ} {z : Fin (s+1) → Stock d} {R : ℝ}

section
variable {U W : Type} [Fintype U] [Fintype W]

theorem eval_sum (a : U → ℤ) (b : W → ℤ) (x : U → ℝ) (y : W → ℝ) :
    evaluate (Sum.elim a b) (Sum.elim x y) = evaluate a x + evaluate b y := by
  simp [evaluate,Fintype.sum_sum_type]

theorem eval_unit [DecidableEq U] (i : U) (x : U → ℝ) : evaluate (unitRow i) x = x i := by
  simp [evaluate,unitRow,ite_mul]

theorem eval_empty (x : U → ℝ) : evaluate 0 x = 0 := by simp [evaluate]

theorem eval_neg (a : U → ℤ) (x : U → ℝ) : evaluate (-a) x = -evaluate a x := by
  simp [evaluate,Finset.sum_neg_distrib]

theorem eval_diff (a b : U → ℤ) (x : U → ℝ) :
    evaluate (a-b) x = evaluate a x - evaluate b x := by
  simp [evaluate,sub_mul,Finset.sum_sub_distrib]

theorem eval_scale (a : U → ℤ) (x : U → ℝ) (t : ℝ) :
    evaluate a (t • x) = t * evaluate a x := by
  simp [evaluate,Finset.mul_sum,mul_left_comm]

end

omit [Fintype X] in
theorem eval_gain (k : Fin s) (i : Fin d) :
    evaluate (fun p : Fin s × Fin c => if p.1 = k then V.column k p.2 i else 0)
        (fun p => n p.1 p.2) = V.gain n k i := by
  simp [evaluate,Fintype.sum_prod_type,Finset.sum_ite_irrel,gain,mul_comm]

@[simp] theorem outer (j : J) : evaluate (V.equations (.inl j)) (pack w n z) =
    evaluate (V.L j) w := by
  simp [equations,pack,eval_sum,eval_empty]

@[simp] theorem start (i : Fin d) : evaluate (V.equations (.inr (.inl i))) (pack w n z) =
    project V.left w i - z 0 i := by
  simp [equations,pack,eval_sum,eval_empty,eval_neg,eval_unit,project,sub_eq_add_neg]

@[simp] theorem finish (i : Fin d) :
    evaluate (V.equations (.inr (.inr (.inl i)))) (pack w n z) =
      z (Fin.last s) i - project V.right w i := by
  simp [equations,pack,eval_sum,eval_empty,eval_neg,eval_unit,project,sub_eq_add_neg,add_comm]

@[simp] theorem balance (k : Fin s) (i : Fin d) :
    evaluate (V.equations (.inr (.inr (.inr (k,i))))) (pack w n z) =
      defect z (V.gain n) k i := by
  simp only [equations,pack,eval_sum,eval_empty,eval_diff,eval_unit,eval_gain,
    defect,Pi.sub_apply,Pi.add_apply]
  abel

@[simp] theorem side (t : T) : evaluate (V.outputs (.inl t)) (pack w n z) =
    evaluate (V.O t) w := by simp [outputs,pack,eval_sum,eval_empty]

@[simp] theorem count (k : Fin s) (a : Fin c) :
    evaluate (V.outputs (.inr (.inl (k,a)))) (pack w n z) = n k a := by
  simp [outputs,pack,eval_sum,eval_empty,eval_unit]

@[simp] theorem stock (k : Fin (s+1)) (i : ↥V.active) :
    evaluate (V.outputs (.inr (.inr (k,i)))) (pack w n z) = z k i.val := by
  simp [outputs,pack,eval_sum,eval_empty,eval_unit]

omit [Fintype X] in
theorem gain_mem (hv : V.Valid M) (n : Fin s → Fin c → ℝ) (k : Fin s) :
    V.gain n k ∈ V.space := by
  have he : V.gain n k = ∑ a, n k a • liftRow (V.column k a) := by
    funext i
    simp [gain,Finset.sum_apply,liftRow]
  rw [he]
  exact V.space.sum_mem fun a _ => V.space.smul_mem _ (hv.mem k a)

end VASS.Linear.Ordered.Visits
