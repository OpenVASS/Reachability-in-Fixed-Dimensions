import Proofs.Upper.Blocks.Tally

/-! In a shortest expression of an integer as a sum of available
bounded integers, at most one *value* can have a large multiplicity. -/

namespace VASS.Ordinary.Raw.Line

variable {w u : List ℤ} {a b : ℤ} {m M : ℕ}

theorem peel (h : m ≤ w.count a) :
    ∃ u, w.Perm (List.replicate m a ++ u) ∧ u ⊆ w ∧
      ∀ b, b ≠ a → u.count b = w.count b := by
  induction m generalizing w with
  | zero => exact ⟨w,.refl _,List.Subset.refl _,fun _ _ => rfl⟩
  | succ m ih =>
    have ha := List.count_pos_iff.mp (show 0 < w.count a by omega)
    obtain ⟨u,hu,he,hm⟩ := ih (w := w.erase a) (by rw [List.count_erase];simp;omega)
    rw [List.replicate_succ]
    exact ⟨u,(List.perm_cons_erase ha).trans (.cons _ hu),he.trans List.erase_subset,
      fun b hb => (hm _ hb).trans (List.count_erase_of_ne hb)⟩

def Minimal (w : List ℤ) := ∀ u : List ℤ, u ⊆ w → u.sum = w.sum → w.length ≤ u.length

theorem shortest (w : List ℤ) : ∃ u, u ⊆ w ∧ u.sum = w.sum ∧ Minimal u := by
  classical
  let P (n : ℕ) := ∃ u, u ⊆ w ∧ u.sum = w.sum ∧ u.length = n
  have h : ∃ n, P n := ⟨_,w,List.Subset.refl _,rfl,rfl⟩
  obtain ⟨u,he,hs,hl⟩ := Nat.find_spec h
  exact ⟨u,he,hs,fun v hv hvs => hl.trans_le
    (Nat.find_min' h ⟨v,hv.trans he,hvs.trans hs,rfl⟩)⟩

theorem Minimal.nonzero (h : Minimal w) (ha : a ∈ w) : a ≠ 0 := by
  rintro rfl
  have hp := List.perm_cons_erase ha
  have hh := h _ List.erase_subset (by simpa using hp.sum_eq.symm)
  have := hp.length_eq
  rw [List.length_cons] at this
  omega

theorem same_or_opposite (he : a.natAbs ≤ b.natAbs) (hne : a ≠ b) :
    ((b.natAbs : ℤ)*a = a.natAbs*b ∧ a.natAbs < b.natAbs) ∨
      (b.natAbs : ℤ)*a + a.natAbs*b = 0 := by
  rcases Int.natAbs_eq a with h|h <;> rcases Int.natAbs_eq b with g|g
  · left;exact ⟨by rw [h,g];simp only [Int.natAbs_natCast];ring,by omega⟩
  · right;rw [h,g];simp only [Int.natAbs_neg, Int.natAbs_natCast];ring
  · right;rw [h,g];simp only [Int.natAbs_neg, Int.natAbs_natCast];ring
  · left;exact ⟨by rw [h,g];simp only [Int.natAbs_neg, Int.natAbs_natCast];ring,by omega⟩

theorem Minimal.unique_ordered (h : Minimal w) (hb : b ∈ w)
    (he : a.natAbs ≤ b.natAbs) (h₁ : b.natAbs ≤ w.count a) (h₂ : a.natAbs ≤ w.count b) :
    a = b := by
  by_contra hn
  obtain ⟨u,hp,hu,hc⟩ := peel h₁
  have hl := hp.length_eq
  rw [List.length_append,List.length_replicate] at hl
  have hs := hp.sum_eq
  rw [List.sum_append,List.sum_replicate,nsmul_eq_mul] at hs
  rcases same_or_opposite he hn with ⟨he,hlt⟩ | he
  · have hm := h (List.replicate a.natAbs b ++ u)
      (List.append_subset.mpr ⟨List.replicate_subset.mpr (.inr hb),hu⟩)
      (by rw [List.sum_append,List.sum_replicate,nsmul_eq_mul,hs,he])
    rw [List.length_append,List.length_replicate] at hm
    omega
  · obtain ⟨v,hv,hvu,_⟩ := peel (a := b) (w := u) (m := a.natAbs) (by rwa [hc _ (Ne.symm hn)])
    have hg := hv.sum_eq
    rw [List.sum_append,List.sum_replicate,nsmul_eq_mul] at hg
    have hm := h v (hvu.trans hu) (by rw [hs,hg,← add_assoc,he,zero_add])
    have := hv.length_eq
    rw [List.length_append,List.length_replicate] at this
    have := h.nonzero hb
    omega

end VASS.Ordinary.Raw.Line
