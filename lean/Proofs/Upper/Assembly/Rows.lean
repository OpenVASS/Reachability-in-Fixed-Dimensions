import Statements.Assembly
import Proofs.Upper.Dual.Bound
import Proofs.Upper.Linear.Read

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Finset

noncomputable section

variable {d h l r N M S T Q D P R W : ℕ}

namespace Assembly

open scoped Classical

variable {A : Assembly d h} {i j : Fin h} {b : Bool} {x y : A.X → ℝ}

section
variable {α β : Type} [Fintype α] [Fintype β]

theorem gather_read (f : α → β) (a : α → ℤ) (x : β → ℕ) :
    read (gather f a) x = read a (x ∘ f) := by
  simp only [gather,Linear.read,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem gather_eval (f : α → β) (a : α → ℤ) (x : β → ℝ) :
    evaluate (gather f a) x = evaluate a (x ∘ f) := by
  simp only [gather,evaluate,Int.cast_sum,Int.cast_ite,Int.cast_zero,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem unit_read (i : α) (x : α → ℕ) : read (unit i) x = x i := by simp [Linear.read,unit]

theorem unit_eval (i : α) (x : α → ℝ) : evaluate (unit i) x = x i := by simp [evaluate,unit]

theorem plus (a b : α → ℤ) (x : α → ℝ) :
    evaluate (a+b) x = evaluate a x + evaluate b x := by simp [evaluate,add_mul,sum_add_distrib]

theorem minus (a b : α → ℤ) (x : α → ℝ) :
    evaluate (a-b) x = evaluate a x - evaluate b x := by simp [evaluate,sub_mul,sum_sub_distrib]

theorem plus_read (a b : α → ℤ) (x : α → ℕ) :
    read (a+b) x = read a x + read b x := by simp [Linear.read,add_mul,sum_add_distrib]

theorem minus_read (a b : α → ℤ) (x : α → ℕ) :
    read (a-b) x = read a x - read b x := by simp [Linear.read,sub_mul,sum_sub_distrib]

end

theorem local_eq (j : Fin (h+1)) (k : (A.gap j).R) :
    evaluate (A.row (.inl ⟨j,k⟩)) x = evaluate ((A.gap j).row k) (x ∘ A.gapVar j) :=
  gather_eval ..

theorem across (i : Fin h) (k : Fin d) :
    evaluate (A.row (.inr (i,k))) x =
      evaluate ((A.slot i).level k) (x ∘ A.port i false) -
      evaluate ((A.slot i).level k) (x ∘ A.port i true) := by
  rw [row,minus,gather_eval,gather_eval]

theorem mark_eq (t : A.Marks) :
    evaluate (A.mark t) x = x (A.port t.1 t.2.1 t.2.2.val) := unit_eval ..

theorem var_eq {α : Type} (x : A.X → α) (i : Fin h) (b : Bool) :
    x ∘ A.varAt i b = Sum.elim (x ∘ A.port i b) (x ∘ A.privateVar i b) := by
  funext a
  cases a <;> rfl

theorem check_eq (t : A.Tests i) :
    evaluate (A.check i t) x =
      evaluate ((A.side i t.1).test t.2)
        (Sum.elim (x ∘ A.port i t.1) (x ∘ A.privateVar i t.1)) := by
  rw [check,gather_eval,var_eq]

theorem end_eq (i : Fin h) (b : Bool) :
    Visits.project (A.endRow i b) x =
      (A.side i b).shifted (x ∘ A.port i b) (x ∘ A.privateVar i b) := by
  funext k
  exact (plus _ _ _).trans (congrArg₂ (·+·) (unit_eval _ _) (gather_eval _ _ _))

theorem annihilate (ha : A.LevelData) (i : Fin h) (b : Bool) (k : Fin d) :
    evaluate ((A.slot i).level k) (Visits.project (A.endRow i b) x) =
      evaluate ((A.slot i).level k) (x ∘ A.port i b) := by
  rw [end_eq,SideData.shifted,evaluate_add,((ha i).1 _).mp ((ha i).2 b _) k,add_zero]

theorem zero_row (z : Stock d) :
    evaluate (0 : Fin d → ℤ) z = 0 := by simp [evaluate]

end Assembly
end
end VASS.Ordinary.Raw.Terminal
