import Proofs.Upper.ProjectedStack.Theorem
import Statements.StackStock

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L V U M p q n : ℕ} {G w u v r c t : List (Arc d)} {x y z : Config d}
  {W : Finset (Fin d)} {A : Chunk d} {a : Arc d} {cs : List (List (Arc d))}

variable {H : Space d} {m : Fin n → Stock d} {J D : Finset (Fin d)}
  {α : Stock d} {E : ℕ}

@[simp] theorem before_zero (m : Fin n → Stock d) : beforeSum m 0 = 0 := by
  simp [beforeSum]

theorem before_full (m : Fin n → Stock d) {b : ℕ} (hb : n ≤ b) :
    beforeSum m b = ∑ k, m k :=
  Finset.sum_congr rfl fun k _ => if_pos (k.isLt.trans_le hb)

theorem before_step (m : Fin n → Stock d) (k : Fin n) :
    beforeSum m (k.val+1) = beforeSum m k.val + m k := by
  have he : beforeSum m (k.val+1) = beforeSum m k.val +
      ∑ j, if j = k then m j else 0 := by
    rw [beforeSum,beforeSum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy j.val k.val with h|h|h
    · simp [h,Nat.lt_succ_of_lt h,show j ≠ k from fun he => h.ne (congrArg Fin.val he)]
    · rw [Fin.ext h];simp
    · simp [not_lt_of_ge (Nat.succ_le_of_lt h),not_lt_of_ge h.le,
        show j ≠ k from fun he => h.ne' (congrArg Fin.val he)]
  simpa using he

namespace Closing

noncomputable def moves (h : Closing G W x w cs M V) (k : Fin w.length) :=
  liftRow (effect (cs.get ⟨k.val,k.isLt.trans_le h.count.ge⟩))

theorem options (h : Closing G W x w cs M V) (k : Fin w.length) :
    ∃ y u, Run G x (w.take (k.val+1)) y ∧ Return G W W (marking y) y.pc u ∧
      liftRow (effect u) = h.moves k := by
  have hk : k.val < cs.length := k.isLt.trans_le h.count.ge
  obtain ⟨y,hy,he⟩ := h.atCut _ _ (List.getElem?_eq_getElem hk)
  exact ⟨y,_,hy,he,rfl⟩

theorem value (h : Closing G W x w cs M V) (b : ℕ) (i : Fin d) :
    beforeSum h.moves b i = (effect (cs.take b).flatten i : ℝ) := by
  induction b with
  | zero => simp
  | succ b ih =>
    by_cases hb : b < w.length
    · have hk : b < cs.length := hb.trans_le h.count.ge
      have he := before_step h.moves ⟨b,hb⟩
      rw [he,Pi.add_apply,ih,List.take_succ_eq_append_getElem hk,
        List.flatten_append,List.flatten_singleton,effect_append,Int.cast_add]
      rfl
    have hc := h.count
    rw [before_full h.moves (by omega : w.length ≤ b+1),List.take_of_length_le (by omega)]
    rw [before_full h.moves (by omega : w.length ≤ b),List.take_of_length_le (by omega)] at ih
    exact ih

end Closing
end VASS.Ordinary.Raw.Terminal
