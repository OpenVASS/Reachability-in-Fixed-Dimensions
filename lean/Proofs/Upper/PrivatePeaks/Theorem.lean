import Proofs.Upper.PrivatePeaks.Remaining

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}

namespace Unraised

theorem cover :
    ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (W : Finset (Fin d)) (p q : ℕ)
      (α : Row d) (w : List (Arc d)) (L s B r T : ℕ),
      d ≤ L → G.length ≤ L → BoundUpdates G L → cycleSpace G ≤ H →
      Walk G p w q → Legal W α w → (∀ i ∈ W, α i ≤ s) → 2 ≤ r →
      rankOn H W ≤ r + rankOn H (Unraised G W p α B w) →
      Travel.Below (Unraised G W p α T w) α w (selectionCost c r 1 (L+s+B)) := by
  obtain ⟨c,hc⟩ := selection_visits
  refine ⟨c,?_⟩
  intro d G H W p q α w L s B r T hd hl hv hg hw hx hs hr hp
  obtain ⟨x,y,hp',hq',hy,he,_⟩ := Travel.paid hw hv hx 0
  have hb : Travel.Below (Unraised G W p α B w) (marking x) w B := by
    intro u v h i hi
    rw [show marking x i = α i from he i (inside hi)]
    exact bounded u v h i hi
  have h₁ : ∀ i ∈ W, x.stock i ≤ s := fun i hi =>
    Int.ofNat_le.mp ((he i hi).trans_le (hs i hi))
  obtain ⟨K,ps,hk,_,_,h₀⟩ := hc G H W _ _ _ _ L s B r hd hl hv hg inside hy h₁ hb hr hp
  have h₂ : Unraised G W p α T w ⊆ K := by
    rw [hp'] at hk
    exact remaining hk (.nil _) inside (Finset.Subset.refl _)
      (fun i hi => by simpa only [effect_nil,add_zero] using he i hi)
  intro u v h i hi
  rw [← he i (inside hi)]
  exact h₀ _ _ h _ (h₂ hi)

end Unraised

theorem private_peaks : PrivatePeaks := by
  obtain ⟨c,hc⟩ := Unraised.cover
  refine ⟨c,?_⟩
  intro d G H W p q α w L s B r T hd hl hv hg hw hx hs hr hp
  refine ⟨hc G H W p q α w L s B r T hd hl hv hg hw hx hs hr hp,?_⟩
  rintro u v k rfl hu g hreturn
  have h' : rankOn H W ≤ r + rankOn H (Unraised G W p α B (u++g)) := by
    rw [Unraised.same hu hreturn]
    exact hp.trans (Nat.add_le_add_left (rankOn_mono H (Unraised.earlier v)) _)
  have hb := hc G H W p k α (u++g) L s B r T hd hl hv hg (hu.append hreturn.trace)
    ((legal_cut hx).1.append hreturn.legal) hs hr h'
  rw [Unraised.same hu hreturn] at hb
  intro a b h i hi
  have ht := hb (u++a) b (by rw [h,List.append_assoc]) i (Unraised.earlier v hi)
  rwa [effect_append,← add_assoc] at ht

end VASS.Ordinary.Raw.Terminal
