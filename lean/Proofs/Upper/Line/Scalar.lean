import Proofs.Upper.Line.Collect

namespace VASS.Ordinary.Raw.Line

variable {w u : List ℤ} {a b : ℤ} {m M : ℕ}

theorem count_length (hs : ∀ a ∈ w, Int.natAbs a ≤ M)
    (h : ∀ a ∈ w, w.count a ≤ M) : w.length ≤ (2*M+1)*M := by
  have he : w.toFinset.card ≤ 2*M+1 := by
    rw [← Finset.card_range (2*M+1)]
    apply Finset.card_le_card_of_injOn (fun x : ℤ => (x+M).toNat)
    · intro a ha
      have := hs a (List.mem_toFinset.mp ha)
      exact Finset.mem_range.mpr (by dsimp only;omega)
    · intro a ha b hb h
      have := hs a (List.mem_toFinset.mp ha)
      have := hs b (List.mem_toFinset.mp hb)
      dsimp only at h
      omega
  rw [← List.sum_toFinset_count_eq_length]
  exact (Finset.sum_le_card_nsmul _ _ M (fun a ha => h a (List.mem_toFinset.mp ha))).trans
    (Nat.mul_le_mul_right _ he)

theorem scalar (w : List ℤ) (hs : ∀ a ∈ w, Int.natAbs a ≤ M) :
    ∃ (v : List ℤ) (a : ℤ) (n : ℕ), v ⊆ w ∧ v.length ≤ (2*M+1)*M ∧
      (a ∈ w ∨ n = 0) ∧ w.sum = v.sum + n*a := by
  obtain ⟨u,hu,he,h⟩ := shortest w
  have hs' (a) (ha : a ∈ u) := hs a (hu ha)
  by_cases hx : ∃ a ∈ u, M < u.count a
  · obtain ⟨a,ha,hm⟩ := hx
    obtain ⟨v,hv,hvu,hc⟩ := peel (le_refl (u.count a))
    refine ⟨v,a,u.count a,hvu.trans hu,count_length (fun b hb => hs' b (hvu hb)) ?_,
      .inl (hu ha),?_⟩
    · intro b hb
      have hb' := hvu hb
      by_cases hne : b = a
      · subst b
        have := hv.count_eq a
        rw [List.count_append,List.count_replicate] at this
        simp at this
        omega
      rw [hc _ hne]
      by_contra! hm'
      apply hne
      rcases le_total b.natAbs a.natAbs with hl|hl
      · exact h.unique_ordered ha hl ((hs' _ ha).trans hm'.le) ((hs' _ hb').trans hm.le)
      · exact (h.unique_ordered hb' hl ((hs' _ hb').trans hm.le) ((hs' _ ha).trans hm'.le)).symm
    · rw [← he,hv.sum_eq,List.sum_append,List.sum_replicate,nsmul_eq_mul,add_comm]
  · push Not at hx
    exact ⟨u,0,0,hu,count_length hs' hx,.inr rfl,by simp [he]⟩

end VASS.Ordinary.Raw.Line
