import Proofs.Upper.SelectionCrossing.Route

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G K w u v : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {J : Journey d} {P : Portion d} {ps : List (Portion d)}
    {Z : Finset (Fin d)} {t : List (Site d)} {i : Fin d}
    {js : List (Journey d)} {bs : List (Arc d)} {R : ℕ → ℕ} {n : ℕ} {e : Arc d}


theorem selection_crossing : SelectionCrossing := by
  obtain ⟨c,hc⟩ := selection_word
  obtain ⟨k,hk⟩ := selection_remainder
  refine ⟨c+1+k,?_⟩
  intro d G H A L s h U r js bs R p q n hd hl hv hg ha hw hp hr ht hm hs hh hn
  by_cases he : A.after = ∅
  · obtain ⟨a,b,ha',hb,hn',hx⟩ :=
      visit_crossing G H A L s h U r js bs R p q n hv ha hw hp he ht hs hh hn
    obtain ⟨t,ht',hc',hp'⟩ :=
      hc G H A L s h U r _ _ hd hl hv hg ha hr ((hm hb).trans hh) hx
    have h₀ : s ≤ R a := hs.trans (hm ha')
    have h₁ : R a ≤ U :=
      (hm (by omega : a ≤ q)).trans (hh.trans (WordCut.afford ha))
    have h₂ := (selectionCost.doubled (c := c) hr
      (by omega : L+s+(R a+L) ≤ L+R a+(L+R a))).trans
      (selectionCost.mono (Nat.le_add_right _ k) le_rfl le_rfl le_rfl)
    have h₃ := (selectionCost.doubled (c := c) hr
      (by omega : L+s+(R a+L)+U ≤ L+U+s+(L+U+s))).trans
      (selectionCost.mono (Nat.le_add_right _ k) le_rfl le_rfl le_rfl)
    exact ⟨a,b,ha',hb,hn',t,ht'.relax h₂ le_rfl,hc'.trans h₂,(hp'.enlarge h₃).pay ha.run⟩
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
  have h₀ := hw.rank (ha.progress.1 hi) hi
  obtain ⟨t,h⟩ := hk G H A L s h U r hd hl hv hg ha hr (by omega)
  have ht' := licensed_stops _ _ _ _ _ _ _ ha (.inl h.access)
  have h₂ := selectionCost.mono (a := k) (b := c+1+k) (p := r) (m := 1) (Nat.le_add_left ..)
    le_rfl le_rfl (Nat.add_le_add_left hs L)
  have h₃ := selectionCost.mono (a := k) (b := c+1+k) (p := r) (m := 1) (Nat.le_add_left ..)
    le_rfl le_rfl (by omega : L+s+U ≤ L+U+s)
  have h₄ : (selectionCost k r 1 (L+s+U) : ℝ) ≤ selectionCost (c+1+k) r 1 (L+U+s) := by
    exact_mod_cast h₃
  have h₅ := Nat.le_mul_of_pos_left n (show 0 < js.length by rw [ht.length];omega)
  exact ⟨p,q,le_rfl,le_rfl,by omega,t,ht'.relax h₂ hh,h.count.trans h₂,
    fun i _ _ e => (neg_le_neg h₄).trans (h.paid i (Finset.mem_univ _) _ _ e),
    fun i => (h.finish i).trans h₄⟩

end VASS.Ordinary.Raw.Terminal
