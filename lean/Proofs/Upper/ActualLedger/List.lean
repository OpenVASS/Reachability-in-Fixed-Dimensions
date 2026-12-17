import Statements.ActualLedger
import Proofs.Upper.ProjectedStack.Stock
import Proofs.Upper.FailedSelection.Lists

/-! Translate the indexed returns to lists without changing their closing cuts. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}

theorem offered_positions (f : Fin n → Stock d) (a : ℕ)
    (hf : ∀ k, OfferedAt G C (a+k.val+1) (f k)) : OfferedList G C a (a+n) (List.ofFn f) := by
  induction n generalizing a with
  | zero => simp only [List.ofFn_zero]; exact .nil le_rfl
  | succ n ih =>
    rw [List.ofFn_succ]
    have hl := ih (fun k => f k.succ) (a+1) (by
      intro k
      simpa only [Fin.val_succ,add_assoc,add_comm,add_left_comm] using hf k.succ)
    rw [show a + 1 + n = a + (n+1) by omega] at hl
    exact .cons (by omega : a ≤ a+1) (by omega) (hf 0) hl

theorem prefix_sum (f : Fin n → Stock d) (b : ℕ) :
    ((List.ofFn f).take b).sum = beforeSum f b := by
  induction b with
  | zero => simp
  | succ b ih =>
    by_cases h : b < n
    · have hb : b < (List.ofFn f).length := by simpa using h
      rw [List.take_succ_eq_append_getElem hb,List.sum_append,List.sum_singleton,ih]
      simpa using (before_step f ⟨b,h⟩).symm
    rw [List.take_of_length_le (by simpa using (show n ≤ b+1 by omega)),List.sum_ofFn,
      before_full f (by omega : n ≤ b+1)]

theorem of_paid (f : Fin n → Stock d) (hp : Keeps J α f) :
    Ledger.Paid J α (List.ofFn f) := by
  intro u hu i hi
  have he := prefix_sum f u.length
  obtain ⟨w,hw⟩ := hu
  rw [← hw,List.take_left] at he
  rw [he]
  exact hp i hi _

end VASS.Ordinary.Raw.Terminal.Outer
