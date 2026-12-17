import Statements.Aligned
import Proofs.Upper.Blocks.Cover

namespace VASS.Linear.Signed

variable {α : Type} {d M : ℕ} {f : α → Fin d → ℤ} {w : List α} {y : Fin d → ℤ}

def item : α ⊕ Fin d → Option α
  | .inl a => some a
  | .inr _ => none

def data (f : α → Fin d → ℤ) (y : Fin d → ℤ) : α ⊕ Fin d → Fin d → ℤ
  | .inl a, i => f a i
  | .inr j, i => if j = i then -(y i).sign else 0

noncomputable def units (α : Type) (y : Fin d → ℤ) : List (α ⊕ Fin d) :=
  (Finset.univ.toList.map fun j => List.replicate (y j).natAbs (.inr j)).flatten

noncomputable def augment (f : α → Fin d → ℤ) (w : List α) :=
  w.map Sum.inl ++ units α (sumRows f w)

theorem units_drop (y : Fin d → ℤ) : (units α y).filterMap item = [] := by
  simp [units,List.filterMap_flatten,List.map_map,Function.comp_def,item]

theorem original (f : α → Fin d → ℤ) (w : List α) :
    (augment f w).filterMap item = w := by
  rw [augment,List.filterMap_append,units_drop,List.append_nil]
  induction w with
  | nil => rfl
  | cons a w ih => simp only [List.map_cons,List.filterMap_cons,item,ih]

theorem unit_value (y : Fin d → ℤ) (i j : Fin d) :
    sumRows (data f y) (List.replicate (y j).natAbs (.inr j)) i =
      if j = i then -y i else 0 := by
  rw [sumRows,List.map_replicate,List.sum_replicate,nsmul_eq_mul,data]
  split
  · subst j;rw [mul_neg,mul_comm,Int.sign_mul_natAbs]
  · rw [mul_zero]

theorem units_value (f : α → Fin d → ℤ) (y : Fin d → ℤ) (i : Fin d) :
    sumRows (data f y) (units α y) i = -y i := by
  rw [sumRows,units,List.map_flatten,List.sum_flatten,List.map_map,List.map_map]
  change (Finset.univ.toList.map
    (fun j => sumRows (data f y) (List.replicate (y j).natAbs (.inr j)) i)).sum = _
  rw [← List.sum_toFinset _ (Finset.nodup_toList _)]
  simp [unit_value]

theorem zero (f : α → Fin d → ℤ) (w : List α) (i : Fin d) :
    sumRows (data f (sumRows f w)) (augment f w) i = 0 := by
  rw [sumRows,augment,List.map_append,List.sum_append,List.map_map]
  change sumRows f w i + sumRows (data f (sumRows f w)) (units α (sumRows f w)) i = _
  rw [units_value,add_neg_cancel]

end VASS.Linear.Signed
