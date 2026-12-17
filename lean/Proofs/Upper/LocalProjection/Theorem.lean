import Proofs.Upper.LocalProjection.Store
import Proofs.Upper.LocalProjection.Cuts
import Proofs.Upper.SelectionVisits.Theorem
import Proofs.Upper.ActualLedger.Bound

/-! The access cost is independent of the ceiling of the old run.
At most d strict releases follow the first componentwise height estimate. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W J D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}

open Budget Function

theorem LocalProjection.of_global (hg : cycleSpace G ≤ H) (hD : D ⊆ W)
    (hr : rankOn H W ≤ r + rankOn H D) : LocalProjection G W D r := by
  intro Z hZ
  have hs : silentSpace (cycleSpace Z.graph) D ≤ silentSpace H D :=
    fun _ hx => ⟨hg (cycleSpace_mono hZ.sub hx.1),hx.2⟩
  have := rankOn_le hs W
  have := rankOn_silent H hD
  have := rankOn_silent (cycleSpace Z.graph) hD
  omega

theorem local_visits : LocalVisits := by
  obtain ⟨c,hc⟩ := Heights.all_ranks
  obtain ⟨b,hb⟩ := store_inputs (c+5)
  refine ⟨c+1+b,?_⟩
  intro d G W D x y w L s B r hd hl hv hf hw hs hu hr hR
  obtain ⟨K,f,x',y',u,hK,hv',hr',h',he,hi,ht,hx,hm⟩ := hR.lift hl hv hf hw hu
  obtain ⟨hd',hM,hL,hV,hc',hs'⟩ := hb d L s B hd
  let X := elementary b (L+s+B)
  have ha : ∀ i ∈ W, marking x' i ≤ X := by
    intro i h
    change (x'.stock i : ℤ) ≤ X
    rw [hx]
    exact Int.ofNat_le.mpr ((hs _ h).trans hs')
  have hW : W.card ≤ d := by simpa using Finset.card_le_univ W
  have h := LocalProjection.cuts (α := marking x') hr (hc r hr) hK hv' hd' hM hL hV hc'
    h'.walk (actual h' (fun _ _ => rfl)) ha hW hr'
  have hp := h.project he
  rw [hi,ht,hm,show marking x' = marking x by unfold marking;rw [hx]] at hp
  apply hp.grow
  unfold selectionCost elementary
  rw [Nat.add_mul (c+1) b,iterate_add_apply]
  exact iter_both (le_refl r) le_rfl (iter_both hr (Nat.le_mul_of_pos_right _ (Nat.succ_pos d))
    (by omega))

theorem local_selection : LocalSelection := by
  obtain ⟨c,hc⟩ := local_visits
  obtain ⟨b,hb⟩ := Placed.cost_ceiling
  refine ⟨c+1+b+2,?_⟩
  intro d G A L s h U r k hd hl hv ha hr hk hR
  have hk' : 1 ≤ k := by omega
  let B := selectionCost (c+1) r k (L+s)
  have hs := (hc G A.waiting A.after A.start A.finish A.word L s s r hd hl hv
    ha.progress.1 ha.run ha.entry ha.remainder hr hR).grow
    ((selectionCost.mono le_rfl le_rfl hk le_rfl).trans
      (Outer.scale_cost hr hk' (by omega : L+s+s ≤ L+s+(L+s))))
  have hLB : L ≤ B := (Nat.le_add_right L s).trans
    ((Nat.le_add_right ..).trans (selectionCost.ge ..))
  obtain ⟨h₁,h₂⟩ := hb d L B U hd hLB
  apply WithinCuts.select ha hl hv hs
  · exact h₁.trans (selectionCost.compose hr hk' le_rfl)
  have h₃ : max B U ≤ selectionCost (c+1) r k (L+s+U) :=
    max_le (selectionCost.mono le_rfl le_rfl le_rfl (Nat.le_add_right ..))
      ((Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans (selectionCost.ge ..)))
  exact (h₂.trans (elementary_mono b h₃)).trans (selectionCost.compose hr hk' le_rfl)

end VASS.Ordinary.Raw.Terminal
