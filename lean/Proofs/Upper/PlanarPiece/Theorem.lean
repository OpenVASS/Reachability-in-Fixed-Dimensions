import Proofs.Upper.PlanarPiece.Success

/-! The first peak is tested at a middle height. Success uses the
lower window. Failure stores a row up to that height plus the
exchange margin. Both component alternatives use the upper window. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Retain

variable {d L M P n a b i j r k p q s h B N T z c f g X : ℕ} {G K : List (Arc d)}
    {A C : Chunk d} {H : Space d} {S W D : Finset (Fin d)}
    {x y : Stock d} {m : List (Stock d)} {R μ : ℕ → ℕ}
    {cs : List (Visit d P)} {t : List (Site d)}

theorem planar_piece : PlanarPiece := by
  obtain ⟨c,f,g,hsmall⟩ := polar_intervals
  obtain ⟨e,hstore⟩ := strip_cells
  obtain ⟨w,hfew⟩ := Piece.bounded
  obtain ⟨k,hk⟩ := Piece.count g e
  obtain ⟨u,hu⟩ := Piece.cost (f+w)
  refine ⟨c+e,u,k,?_⟩
  intro d L r s a b G A H S R p q z x m hd hl hv hg hs hr h₂ h₀ hplan hsign
    hslot ho hx hp hR hlen
  let X := selectionCost (c+e) 3 1 L
  have hX : L ≤ X := (Nat.le_add_right ..).trans (selectionCost.ge ..)
  have hX' : elementary e L ≤ X := selectionCost.pad (by decide) le_rfl (Nat.le_add_left ..)
  obtain ⟨j,hj,hlen⟩ := Piece.bisect (hk L) hlen
  by_cases ht : AllRaised G A (R j) b
  · obtain ⟨_,hcap,hm⟩ := hu d L r s 0 (R p) 0 X hd hX h₂ (Nat.zero_le _) (Nat.zero_le _)
    exact ⟨p,j,hj,Piece.success hl hv hslot ho hp ht hcap hm⟩
  unfold AllRaised at ht
  push Not at ht
  obtain ⟨i,hi,hi'⟩ := ht
  obtain ⟨B,K,C,o,hv',hcost,hpool⟩ := hstore G A H i hd hl hv hg hr hslot
    (Unraised.mem.mpr ⟨hi,hi'⟩)
  let V := silentSpace H {i}
  have hs' : ∀ i ∈ C.waiting, C.start.stock i ≤ s := by
    rw [o.active,o.start]
    exact fun _ h => hs _ (working_sub _ _ h)
  have hr' : Responsive C.waiting V := by rw [o.active];exact working_responsive _ _
  have h₁ : rankOn V C.waiting ≤ r+1 := by have := o.projected;unfold V;omega
  have ha : ∃ l t, WindowLeft d j q z l t ∧
      let M := selectionCost (f+w) r 1 (X+(L+K.length)+s+R l)
      Service G A S x a b M (R t) M m := by
    rcases hpool with h|h
    · have hw := (Nat.add_le_add_left
        (Scan.width_mono d (Nat.add_le_add_right (le_max_left ..) z)) _).trans hlen
      obtain ⟨l,t,hlt,hh⟩ := hsmall G K A C V S R j q z hd le_rfl hl hv o.toOfferStore
        o.run hs' hv' o.space hr' h₂ h₁ (by rw [o.silent];exact hplan)
        (by rw [o.silent];exact hsign) hR hw a b x m o.count.ge h ho (by rw [o.silent];exact hx) hp
      have h' : selectionCost c 3 1 L ≤ X :=
        selectionCost.mono (Nat.le_add_right ..) le_rfl le_rfl le_rfl
      have hm : selectionCost f r 1 (selectionCost c 3 1 L+K.length+s+R l) ≤
          selectionCost (f+w) r 1 (X+(L+K.length)+s+R l) :=
        selectionCost.mono (Nat.le_add_right ..) le_rfl le_rfl (by omega)
      exact ⟨l,t,hlt,hh.relax hm le_rfl hm⟩
    have hw := (Nat.add_le_add_left
      (Scan.width_mono d (Nat.add_le_add_right (le_max_right ..) z)) _).trans hlen
    have hv'' : BoundUpdates K (L+K.length) :=
      fun _ h i => (hv' _ h i).trans (Nat.le_add_right ..)
    obtain ⟨l,t,hlt,hh⟩ := hfew G K A C V S R j q z x m (hd.trans (Nat.le_add_right ..))
      le_rfl (Nat.le_add_left ..) hX' o.toOfferStore o.run hs' hv'' o.space hr' h₂ h₁ hR
      hw o.count.ge h ho hp
    have hm := selectionCost.mono (Nat.le_add_left w f) (le_refl r) (le_refl 1)
      (le_refl (X+(L+K.length)+s+R l))
    exact ⟨l,t,hlt,hh.relax hm le_rfl hm⟩
  obtain ⟨l,t,⟨hjl,hqt,hw⟩,hh⟩ := ha
  have hm := (hu d L r s (R j) (R l) K.length X hd hX h₂ (hR hjl)
    (hcost.trans (Nat.mul_le_mul_left _ hX'))).1
  exact ⟨l,t,⟨((Nat.le_add_right ..).trans hj.2.2).trans hjl,hqt,hw⟩,hh.relax hm le_rfl hm⟩

end VASS.Ordinary.Raw.Terminal.Outer
