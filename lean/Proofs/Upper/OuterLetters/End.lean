import Statements.OuterLetters
import Proofs.Upper.RunScan.Sweep
import Proofs.Upper.FreshSigns.Theorem

/-! Only the final chunk of a sweep can exhaust its waiting set. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}

theorem level_at (hs : Sweep G s h U W x w y t) (hl : Fresh.Along G x w H L) :
    ∀ C ∈ t, Fresh.Along G C.start C.word H L := by
  induction hs with
  | nil => simp
  | cons ha _ ih =>
    intro C hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hl.first
    exact ih (hl.second ha.run) C hc

theorem no_waiting (hs : Sweep G s h U ∅ x w y t) : t = [] := by
  simpa using hs.length

theorem last_of_empty (hs : Sweep G s h U W x w y t) (hc : C ∈ t)
    (he : C.after = ∅) : t.getLast? = some C := by
  induction hs with
  | nil => exact False.elim (List.not_mem_nil hc)
  | @cons A _ _ rest hg ht ih =>
    rcases List.mem_cons.mp hc with e | e
    · subst C
      rw [he] at ht
      rw [no_waiting ht]
      rfl
    · have h := ih e
      cases rest with
      | nil => exact False.elim (List.not_mem_nil e)
      | cons => exact h

end VASS.Ordinary.Raw.Terminal.Outer
