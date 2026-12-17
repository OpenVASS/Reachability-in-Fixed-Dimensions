import Proofs.Upper.Euler.Circuit
import Proofs.Upper.Access.Cycles

namespace VASS.Ordinary

variable {d p q r n m V : ℕ} {G P Q t u v w g : List (Arc d)} {a : Arc d}
    {S : Finset (Fin d)} {x y : Row d}

theorem Balanced.copies (h : Balanced t) (m : ℕ) : Balanced (Ordinary.copies t m) := by
  induction m with
  | zero => exact .refl _
  | succ m ih => rw [copies_succ];exact h.append ih

theorem copies_perm (he : t.Perm u) (n : ℕ) : (copies t n).Perm (copies u n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih => rw [copies_succ,copies_succ];exact he.append ih

theorem copies_append (u v : List (Arc d)) (n : ℕ) :
    (copies (u ++ v) n).Perm (copies u n ++ copies v n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [copies_succ,copies_succ u,copies_succ v]
    refine (ih.append_left (u ++ v)).trans ?_
    simp only [List.append_assoc]
    exact (List.perm_append_comm_assoc v (copies u n) _).append_left u

theorem copies_subset (h : t ⊆ G) (m : ℕ) : copies t m ⊆ G := by
  induction m with
  | zero => exact List.nil_subset _
  | succ m ih => rw [copies_succ];exact List.append_subset.mpr ⟨h,ih⟩

theorem extract_inventory (hu : u ⊆ t) (hm : u.length+1 ≤ m) :
    ∃ v, (copies t m).Perm (u ++ v) ∧ t ⊆ v := by
  induction u generalizing m with
  | nil =>
    cases m with
    | zero => simp at hm
    | succ m =>
      rw [copies_succ]
      exact ⟨_,.refl _,fun _ h => List.mem_append_left _ h⟩
  | cons a u ih =>
    cases m with
    | zero => simp at hm
    | succ m =>
      obtain ⟨ha,h⟩ := List.cons_subset.mp hu
      obtain ⟨v,hv,ht⟩ := ih h (Nat.le_of_succ_le_succ hm)
      rw [copies_succ]
      refine ⟨t.erase a ++ v,((List.perm_cons_erase ha).append hv).trans ?_,
        fun _ e => List.mem_append_right _ (ht e)⟩
      exact .cons _ (List.perm_append_comm_assoc ..)

namespace Euler

theorem fill (hr : Rooted G p) (hp : Walk G p P p) (hq : Walk G p Q p)
    (ht : Balanced t) (hg : Balanced g) (hs : t ⊆ G) (hf : G ⊆ t) (hi : g ⊆ G)
    (hm : P.length + Q.length + 1 ≤ m) (N : ℕ) :
    ∃ v, Walk G p v p ∧ (P ++ v ++ Q).Perm (copies t m ++ copies g N) := by
  have he : P ++ Q ⊆ t := (List.append_subset.mpr ⟨hp.subset,hq.subset⟩).trans hf
  obtain ⟨r,hv,hu⟩ := extract_inventory he (m := m) (by simpa using hm)
  have hb := (hp.balanced.append hq.balanced).remove ((ht.copies m).perm hv)
  have hs' : r ⊆ G := fun _ h =>
    copies_subset hs m (hv.symm.subset (List.mem_append_right _ h))
  obtain ⟨v,hw,hperm⟩ := euler_circuit G p (r ++ copies g N) hr
    (List.append_subset.mpr ⟨hs',copies_subset hi N⟩) (fun _ h => List.mem_append_left _ (hu (hf h)))
    (hb.append (hg.copies N))
  refine ⟨v,hw,?_⟩
  refine (((hperm.append_left P).append_right Q).trans ?_).trans ((hv.symm).append_right _)
  simp only [List.append_assoc]
  rw [← List.append_assoc r]
  exact List.Perm.append_left _ List.perm_append_comm

end Euler
end VASS.Ordinary
