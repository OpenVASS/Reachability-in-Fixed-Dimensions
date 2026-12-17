import Proofs.Upper.LineContacts.Line

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Linear.Selection Finset

namespace StockPath

variable {d n l p r s : ℕ} {m : Fin n → Stock d} {a b c f : Fin n → ℝ}
  {J : Finset (Fin d)} {α : Stock d} {i : Fin d} {k : Fin n} {x y t : ℝ}
variable {j u v : Fin n} {H : Space d}

theorem contacts_iff :
    k ∈ contacts J α m a l r ↔ l ≤ k.val ∧ k.val+1 < r ∧ ∃ i, Contact J α m a i k := by
  classical
  simp [contacts]

theorem active_sub (a : Fin n → ℝ) (l p r : ℕ) :
    active a l r ⊆ active a l p ∪ active a p r := by
  intro k hk
  obtain ⟨h₁,h₂,h₃⟩ := active_iff.mp hk
  rcases lt_or_ge k.val p with h|h
  · exact mem_union_left _ (active_iff.mpr ⟨h₁,h,h₃⟩)
  exact mem_union_right _ (active_iff.mpr ⟨h,h₂,h₃⟩)

theorem contacts_after (hk : k ∈ contacts J α m a l r) :
    contacts J α m a (k.val+1) r ⊂ contacts J α m a l r := by
  refine ⟨?_,fun he => Nat.lt_irrefl _ (contacts_iff.mp (he hk)).1⟩
  intro j hj
  obtain ⟨h₁,h₂,h₃⟩ := contacts_iff.mp hj
  exact contacts_iff.mpr ⟨(contacts_iff.mp hk).1.trans (Nat.le_of_lt h₁),h₂,h₃⟩

theorem Optimal.bound (h : Optimal J α m a)
    (hn : (contacts J α m a l r).card < s) : (active a l r).card ≤ s * (2*d) := by
  classical
  induction s generalizing l with
  | zero => omega
  | succ s ih =>
    let u := contacts J α m a l r
    by_cases he : u.Nonempty
    · obtain ⟨k,hk,hmin⟩ := exists_min_image u Fin.val he
      have hu : Unbroken J α m a l (k.val+1) := by
        intro i j hj hl hr
        have h' := (contacts_iff.mp hk).2.1
        have := hmin j (contacts_iff.mpr ⟨hl,hr.trans h',i,hj⟩)
        omega
      have h₁ := h.count hu
      have h₂ := ih (l := k.val+1)
        (lt_of_lt_of_le (card_lt_card (contacts_after hk)) (Nat.le_of_lt_succ hn))
      rw [Nat.succ_mul,add_comm]
      exact (card_le_card (active_sub a l (k.val+1) r)).trans
        ((card_union_le ..).trans (Nat.add_le_add h₁ h₂))
    have hu : Unbroken J α m a l r :=
      fun i j hj hl hr => he ⟨j,contacts_iff.mpr ⟨hl,hr,i,hj⟩⟩
    exact (h.count hu).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos s))

end StockPath
end VASS.Ordinary.Raw.Terminal
