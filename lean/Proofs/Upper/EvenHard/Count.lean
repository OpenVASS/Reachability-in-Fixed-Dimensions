import Proofs.Complexity.Streams
import Statements.Embedding
import Statements.EvenEncoding

/-! A rendered list has a computable number of edges. This also
writes the two unary headers of the ordinary binary encoding. -/

namespace VASS.Ordinary.EvenMachine

open Numerical

variable {X : Type} {k d : ℕ} {V : (X → ℕ) → Prop}
    {g : X → Graph (Fin d)} {n : X → ℕ}

private theorem concat_length_any {α : Type} (f : ℕ → List α) (m : ℕ) :
    (concat f m).length = sum (fun i => (f i).length) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [concat,List.length_append,ih,sum]

theorem rendered_length (h : Render k d V g) :
    Computes k V (fun x => (g x).length) := by
  induction h with
  | nil => exact .const 0
  | edge => exact .const 1
  | append _ _ ha hb =>
    simp only [List.length_append]
    exact ha.add hb
  | over hn _ ih =>
    simp only [concat_length_any]
    exact hn.total ih

private theorem concat_true (m : ℕ) :
    concat (fun _ => [true]) m = List.replicate m true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [concat_succ]
    exact congrArg (List.cons true) ih

theorem written_count (h : Computes k V n) :
    Written k V (fun x => count (n x)) := by
  have hbody : Written k (index V) (fun _ => [true]) := .const _
  simpa only [count,concat_true] using (Written.over h hbody).append (.const [false])

theorem written_headers (h : Render k d V g) :
    Written k V (fun x => count d ++ count (g x).length) :=
  (Written.const _).append (written_count (rendered_length h))

end VASS.Ordinary.EvenMachine
