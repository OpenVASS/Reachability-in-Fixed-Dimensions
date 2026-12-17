import Proofs.Upper.ScanForm.Sheet

namespace VASS.Ordinary.Raw.Terminal

open Travel Finset Linear Linear.Ordered

noncomputable section
open scoped Classical

variable {d K C P R W S Q T D H p q : ℕ} {G : List (Arc d)}
  {J U : Finset (Fin d)} {V : Submodule ℝ (Stock d)}

namespace Scan

variable {k : Segment d} {s : List (Segment d)} {b : Row d}

variable {B : Sheet d} {r : ℕ} {m : k.Y → ℕ} {y : B.Y → ℕ} {a : Row d}

theorem sheet_read (M : Finset (Fin d)) (t : B.U) (a : Stocking d) (y : B.Y → ℕ) :
    read ((B.data M).test t) (Sum.elim a y) = B.valI t (fun i => a i) y := by
  change read (Sum.elim _ (B.body t)) (Sum.elim a y) = _
  simp only [Sheet.valI,Linear.read,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  congr 1
  cases B.source t <;> simp [stockRow,charge,Assembly.unit,ite_mul]

theorem mov (b : List (Check d)) (i : Fin d) :
    read (k.stepSum b i) m = movement (k.atCount m r).moves b i := by
  induction b with
  | nil => simp [Segment.stepSum,movement,Linear.read]
  | cons j b ih =>
    change read (k.step j i + k.stepSum b i) m = _
    rw [Assembly.plus_read,ih]
    simp [Segment.atCount,movement]

theorem bill_read :
    read (push B k C J).bill (pack B k r m y) = (r : ℤ) + read B.bill y := by
  simp [push,pack,Linear.read,Fintype.sum_sum_type,Fintype.sum_option]

theorem head_read (t : Head k J) :
    (push B k C J).valI (.inl t) a (pack B k r m y) =
      a t.1.val + read (k.stepSum (k.part.stops.take t.2.val) t.1.val) m -
        (C : ℤ)*((r : ℤ) + read B.bill y) := by
  simp [Sheet.valI,push,pack,charge,Linear.read,Fintype.sum_sum_type,Fintype.sum_option,
    mul_add,mul_sum,mul_assoc]
  ring

theorem carry_read (o : Option (Fin d)) :
    charge a (carry k o) + read (transfer k C o) (fun z => z.elim r m) =
      charge ((k.atCount m r).next C a) o := by
  cases o with
  | none => simp [charge,transfer,carry,Linear.read]
  | some i =>
    rw [charge,Stage.next]
    change _ = if i ∈ k.part.activate then (r : ℤ) else a i +
      movement (k.atCount m r).moves k.part.stops i - ↑(C*r)
    rw [← mov]
    by_cases h : i ∈ k.part.activate <;>
      simp [carry,charge,transfer,h,Linear.read,Fintype.sum_option]
    ring

theorem tail_read (t : B.U) :
    (push B k C J).valI (.inr t) a (pack B k r m y) =
      B.valI t ((k.atCount m r).next C a) y := by
  rw [Sheet.valI,Sheet.valI,← carry_read,add_assoc]
  simp [push,pack,Linear.read,Fintype.sum_sum_type]

theorem shift_read (i : Fin d) :
    read ((push B k C J).move i) (pack B k r m y) =
      (k.atCount m r).advance i + read (B.move i) y := by
  rw [Stage.advance,Part.gain]
  change _ = (r : ℤ)*k.dir i + movement (k.atCount m r).moves k.part.stops i + _
  rw [← mov]
  simp [push,pack,Linear.read,Fintype.sum_sum_type,Fintype.sum_option,mul_comm]

end Scan
end
end VASS.Ordinary.Raw.Terminal
