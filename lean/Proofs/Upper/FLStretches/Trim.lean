import Proofs.Upper.FLStretches.Geometry

/-! If there are at least n+3 intervals, the next n+1 after the
first all lie strictly inside the original interval of cuts. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

def internalIndex {m n : ℕ} (h : n+3 ≤ m) (i : Fin (n+1)) : Fin m :=
  ⟨i.val+1,by have := i.isLt; omega⟩

@[simp] theorem internalIndex_val {m n : ℕ} (h : n+3 ≤ m) (i : Fin (n+1)) :
    (internalIndex h i).val = i.val+1 := rfl

theorem trim_intervals {m n q : ℕ} {first last : Fin m → ℕ}
    (h : n+3 ≤ m) (ord : OrderedIntervals first last) (ends : ∀ i, last i ≤ q) :
    OrderedIntervals (fun i => first (internalIndex h i)) (fun i => last (internalIndex h i)) ∧
      ∀ i, 0 < first (internalIndex h i) ∧ last (internalIndex h i) < q := by
  refine ⟨⟨fun i => ord.nonempty _,fun i j hij => ord.separated _ _ ?_⟩,?_⟩
  · change i.val+1 < j.val+1
    exact Nat.add_lt_add_right hij _
  intro i
  have hi := i.isLt
  let l : Fin m := ⟨i.val,by omega⟩
  let r : Fin m := ⟨i.val+2,by omega⟩
  have hl : l < internalIndex h i := by change i.val < i.val+1; omega
  have hr : internalIndex h i < r := by change i.val+1 < i.val+2; omega
  exact ⟨(Nat.zero_le _).trans_lt (ord.separated _ _ hl),
    (ord.separated _ _ hr).trans_le ((ord.nonempty r).trans (ends r))⟩

end VASS.Ordinary.Raw.Terminal.Redemption.FL
