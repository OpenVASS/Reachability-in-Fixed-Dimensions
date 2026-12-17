import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max

/-! Marked stretches divide a string into at most one more
unmarked block than the number of marks. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

theorem count_blocks {a b F : ℕ} {I : Finset ℕ} (hab : a ≤ b)
    (hI : I ⊆ Finset.Ico a b)
    (hgap : ∀ l r, a ≤ l → l ≤ r → r ≤ b → Disjoint I (Finset.Ico l r) → r-l ≤ F) :
    b-a+1 ≤ (I.card+1)*(F+1) := by
  induction I using Finset.strongInductionOn generalizing a b with
  | _ I ih =>
    by_cases h : I.Nonempty
    · let i := I.min' h
      have hi : i ∈ I := Finset.min'_mem _ _
      have hi' := Finset.mem_Ico.mp (hI hi)
      have hp : Disjoint I (Finset.Ico a i) := by
        apply Finset.disjoint_left.mpr
        intro j hj hj'
        exact (not_lt_of_ge (Finset.min'_le I j hj)) (Finset.mem_Ico.mp hj').2
      have ha := hgap a i le_rfl hi'.1 hi'.2.le hp
      have hs : I.erase i ⊆ Finset.Ico (i+1) b := by
        intro j hj
        have hne := (Finset.mem_erase.mp hj).1
        have hmem := (Finset.mem_erase.mp hj).2
        have hle : i ≤ j := Finset.min'_le I j hmem
        exact Finset.mem_Ico.mpr ⟨by omega,(Finset.mem_Ico.mp (hI hmem)).2⟩
      have hd := ih (I.erase i) (Finset.erase_ssubset hi) (a:=i+1) (b:=b)
        (by omega) hs (fun l r hl hlr hr hd => hgap l r (by omega) hlr hr
          (Finset.disjoint_left.mpr fun j hj hj' => by
            have he := (Finset.mem_Ico.mp hj').1
            exact Finset.disjoint_left.mp hd (Finset.mem_erase.mpr ⟨by omega,hj⟩) hj'))
      have hcard : (I.erase i).card + 1 = I.card := by
        rw [Finset.card_erase_of_mem hi]
        have := Finset.card_pos.mpr h
        omega
      rw [hcard] at hd
      calc
        b-a+1 = (i-a+1)+(b-(i+1)+1) := by omega
        _ ≤ (F+1)+I.card*(F+1) := Nat.add_le_add (Nat.succ_le_succ ha) hd
        _ = _ := by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
    · have e := Finset.not_nonempty_iff_eq_empty.mp h
      subst I
      have hh := hgap a b le_rfl hab le_rfl (by simp)
      simpa using Nat.succ_le_succ hh

end VASS.Ordinary.Raw.Terminal.Redemption.FL
