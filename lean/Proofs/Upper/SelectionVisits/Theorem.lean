import Proofs.Upper.SelectionVisits.Lift

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X : ℕ} {G K w u v : List (Arc d)}
    {W F J D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ} {P : Portion d} {ps : List (Portion d)}

open Budget Function

theorem selection_visits : SelectionVisits := by
  obtain ⟨c,hc⟩ := selection_store
  obtain ⟨b,hb⟩ := store_inputs c
  refine ⟨c+b,?_⟩
  intro d G H W F x y w L s B r hd hl hv hg hf hw hs hu hr hR
  obtain ⟨K,f,x',y',u,hK,hv',hr',h',he,hi,ht,hx,hm⟩ := store_cover hl hv hg hf hw hu
  obtain ⟨hd',hM,hL,hV,hc',hs'⟩ := hb d L s B hd
  let X := elementary b (L+s+B)
  have ha : ∀ i ∈ W, marking x' i ≤ X := by
    intro i h
    change (x'.stock i : ℤ) ≤ X
    rw [hx]
    exact Int.ofNat_le.mpr ((hs _ h).trans hs')
  have h := (hc K W x'.pc y'.pc (marking x') u (storedSize d L B) L r X hK hv' hr hd'
    hM hL hV hc' h'.walk (actual h' (fun _ _ => rfl)) ha).1 (by omega)
  have h₀ := h.project he
  rw [hi,ht,hm,show marking x' = marking x by unfold marking;rw [hx]] at h₀
  apply h₀.grow
  unfold selectionCost X elementary
  rw [Nat.mul_one,iterate_add_apply]
  exact iter_both (le_refl r) le_rfl (iter_both hr le_rfl (by omega))

theorem selectionCost.doubled {Y : ℕ} (hr : 2 ≤ r) (hx : X ≤ Y+Y) :
    selectionCost c r 1 X ≤ selectionCost (c+1) r 1 Y := by
  unfold selectionCost
  rw [Nat.mul_one,Nat.mul_one,iterate_succ_apply]
  exact iter_both (le_refl r) le_rfl ((show X+c ≤ Y+(Y+(c+1)) by omega).trans
    ((F_two_add (Nat.le_add_right ..) le_rfl).trans (F_index hr _)))

theorem Chunk.Good.remainder (ha : A.Good G s h U) :
    Travel.Below A.after (marking A.start) A.word s := by
  intro u v he i hi
  obtain ⟨z,hz,_⟩ := (show Run G A.start (u++v) A.finish from he ▸ ha.run).cut
  rw [marking,← hz.effect_eq]
  exact Int.ofNat_le.mpr (ha.small i hi u v z he hz)

theorem selection_remainder : SelectionRemainder := by
  obtain ⟨c,hc⟩ := selection_visits
  obtain ⟨b,hb⟩ := Placed.cost_ceiling
  refine ⟨c+1+b+2,?_⟩
  intro d G H A L s h U r hd hl hv hg ha hr hR
  let B := selectionCost (c+1) r 1 (L+s)
  have hs := (hc G H A.waiting A.after A.start A.finish A.word L s s r hd hl hv hg
    ha.progress.1 ha.run ha.entry ha.remainder hr hR).grow
    (selectionCost.doubled hr (by omega : L+s+s ≤ L+s+(L+s)))
  have hLB : L ≤ B := (Nat.le_add_right L s).trans
    ((Nat.le_add_right ..).trans (selectionCost.ge ..))
  obtain ⟨h₁,h₂⟩ := hb d L B U hd hLB
  apply WithinCuts.select ha hl hv hs
  · exact h₁.trans (selectionCost.compose hr le_rfl le_rfl)
  have h₃ : max B U ≤ selectionCost (c+1) r 1 (L+s+U) :=
    max_le (selectionCost.mono le_rfl le_rfl le_rfl (Nat.le_add_right ..))
      ((Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans (selectionCost.ge ..)))
  exact (h₂.trans (elementary_mono b h₃)).trans (selectionCost.compose hr le_rfl le_rfl)

end VASS.Ordinary.Raw.Terminal
