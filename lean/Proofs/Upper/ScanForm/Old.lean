import Proofs.Upper.ScanForm.Real

namespace VASS.Ordinary.Raw.Terminal

open Travel Finset Linear Linear.Ordered

noncomputable section
open scoped Classical

variable {d K C P R W S Q T D H p q : ℕ} {G : List (Arc d)}
  {J U : Finset (Fin d)} {V : Submodule ℝ (Stock d)}

namespace Scan

variable {k : Segment d} {s : List (Segment d)} {b : Row d}

variable {B : Sheet d} {r : ℝ} {m : k.Y → ℝ} {y : B.Y → ℝ} {a : Stock d}

theorem zero_blank {y' : (blank d).Y → ℝ} : Visits.project (blank d).move y' = 0 := by
  funext i
  simp [Visits.project,evaluate,blank]

theorem span (h : Scan G J V K W S Q T D p q U b s) (m : (form C J s).Y → ℝ) :
    Visits.project (form C J s).move m ∈ V := by
  induction h with
  | nil => revert m;rw [form];intro m;rw [zero_blank];exact V.zero_mem
  | @cons k s _ _ _ hk _ _ ih =>
    revert m;rw [form];intro m
    rw [decomp (B := form C J s) (k := k) m,shift_eval]
    exact V.add_mem (V.add_mem (V.smul_mem _ hk.span) (hk.shifts _)) (ih _)

theorem old_nn (h : Scan G J V K W S Q T D p q U b s) :
    ∀ j, 0 ≤ (form C J s).old j := by
  induction h with
  | nil => intro j;nomatch j
  | @cons k s _ _ _ hk _ _ ih =>
    rw [form]
    rintro ((_|j)|j)
    · exact le_rfl
    · exact hk.old j
    · exact ih j

theorem free (s : List (Segment d)) :
    evaluate (form C J s).bill (form C J s).old = 0 := by
  induction s with
  | nil => simp [form,blank,evaluate]
  | cons k s ih =>
    let B := form C J s
    change evaluate (push B k C J).bill (pack B k 0 k.old B.old) = _
    rw [bill_eval,zero_add]
    exact ih

theorem old_eq (s : List (Segment d)) :
    Visits.project (form C J s).move (form C J s).old = Segment.total s := by
  induction s with
  | nil => rw [form,zero_blank];simp [Segment.total]
  | cons k s ih =>
    let B := form C J s
    change Visits.project (push B k C J).move (pack B k 0 k.old B.old) = _
    rw [shift_eval,zero_smul,zero_add]
    exact congrArg (_ + ·) ih

theorem old_tests {E : ℝ} (h : Segment.Design J E a s) :
    ∀ t, -E ≤ (form C J s).valR t a (form C J s).old := by
  induction s generalizing a with
  | nil => intro t;nomatch t
  | cons k s ih =>
    rw [Segment.Design] at h
    let B := form C J s
    change ∀ t, -E ≤ (push B k C J).valR t a (pack B k 0 k.old B.old)
    rintro (t|t)
    · rw [head_eval,show evaluate B.bill B.old = 0 from free _,add_zero,mul_zero,sub_zero]
      exact h.1 _ t.1.property _ _ (List.take_append_drop _ _).symm
    · have he : nextR k C 0 k.old a = k.next a := by
        funext i
        simp [nextR,Segment.next]
      rw [tail_eval,he]
      exact ih h.2 _

end Scan
end
end VASS.Ordinary.Raw.Terminal
