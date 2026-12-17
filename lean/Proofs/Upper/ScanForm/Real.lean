import Proofs.Upper.ScanForm.Sheet

namespace VASS.Ordinary.Raw.Terminal

open Travel Finset Linear Linear.Ordered

noncomputable section
open scoped Classical

variable {d K C P R W S Q T D H p q : ℕ} {G : List (Arc d)}
  {J U : Finset (Fin d)} {V : Submodule ℝ (Stock d)}

namespace Scan

variable {k : Segment d} {s : List (Segment d)} {b : Row d}

variable {B : Sheet d} {r : ℝ} {m : k.Y → ℝ} {y : B.Y → ℝ} {a : Stock d}

theorem sheet_eval (M : Finset (Fin d)) (t : B.U) (a : Stock d) (y : B.Y → ℝ) :
    evaluate ((B.data M).test t) (Sum.elim a y) = B.valR t a y := by
  change evaluate (Sum.elim _ (B.body t)) (Sum.elim a y) = _
  simp only [Sheet.valR,evaluate,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  congr 1
  cases B.source t <;> simp [stockRow,charge,Assembly.unit,ite_mul]

theorem bill_eval :
    evaluate (push B k C J).bill (pack B k r m y) = r + evaluate B.bill y := by
  simp [push,pack,evaluate,Fintype.sum_sum_type,Fintype.sum_option]

theorem head_eval (t : Head k J) :
    (push B k C J).valR (.inl t) a (pack B k r m y) =
      a t.1.val + evaluate (k.stepSum (k.part.stops.take t.2.val) t.1.val) m -
        (C : ℝ)*(r + evaluate B.bill y) := by
  simp [Sheet.valR,push,pack,charge,evaluate,Fintype.sum_sum_type,Fintype.sum_option,
    mul_add,mul_sum,mul_assoc]
  ring

def nextR (k : Segment d) (C : ℕ) (r : ℝ) (m : k.Y → ℝ) (a : Stock d) (i : Fin d) :=
  if i ∈ k.part.activate then r else a i + evaluate (k.stepSum k.part.stops i) m - C*r

theorem carry_eval (o : Option (Fin d)) :
    charge a (carry k o) + evaluate (transfer k C o) (fun z => z.elim r m) =
      charge (nextR k C r m a) o := by
  cases o with
  | none => simp [charge,transfer,carry,evaluate]
  | some i =>
    by_cases h : i ∈ k.part.activate <;>
      simp [carry,charge,transfer,h,evaluate,Fintype.sum_option,nextR]
    ring

theorem tail_eval (t : B.U) :
    (push B k C J).valR (.inr t) a (pack B k r m y) =
      B.valR t (nextR k C r m a) y := by
  rw [Sheet.valR,Sheet.valR,← carry_eval,add_assoc]
  simp [push,pack,evaluate,Fintype.sum_sum_type]

theorem shift_eval :
    Visits.project (push B k C J).move (pack B k r m y) =
      r • liftRow k.dir + Visits.project (k.stepSum k.part.stops) m + Visits.project B.move y := by
  funext i
  simp [Visits.project,push,pack,evaluate,Fintype.sum_sum_type,Fintype.sum_option,mul_comm,liftRow]

theorem decomp {α : Type} (x : (Option k.Y ⊕ B.Y) → α) :
    x = pack B k (x (.inl none)) (fun j => x (.inl (some j))) (x ∘ Sum.inr) := by
  funext i
  rcases i with (_ | j)|j <;> rfl

end Scan
end
end VASS.Ordinary.Raw.Terminal
