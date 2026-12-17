import Statements.LocalPrivate
import Proofs.Upper.LocalProjection.Theorem
import Proofs.Upper.PrivatePeaks.Theorem
import Proofs.Upper.SplitVisit.Support

/-! The same failed guard applies to private returns at earlier cuts.
Each component pays for its own projection rank. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}

theorem LocalProjection.weaken (h : LocalProjection G W F r) (he : F ⊆ I) :
    LocalProjection G W I r :=
  fun Z hz => (h Z hz).trans (Nat.add_le_add_left (rankOn_mono _ he) _)

theorem RouteSupport.all (h : w ⊆ G) : RouteSupport G p w G :=
  ⟨List.Subset.refl _,le_rfl,h,fun _ _ _ _ _ _ hw => hw.subset⟩

theorem RouteSupport.initial {K : List (Arc d)} (h : RouteSupport G p w K)
    (hu : u <+: w) : RouteSupport G p u K := by
  obtain ⟨v,hv⟩ := hu
  subst w
  refine ⟨h.graph,h.size,fun _ he => h.word (List.mem_append.mpr (.inl he)),?_⟩
  rintro a b i rfl ha
  exact h.loops a (b++v) i (List.append_assoc ..) ha

theorem RouteProjection.initial (h : RouteProjection G p w W F r) (hu : u <+: w)
    (he : F ⊆ I) : RouteProjection G p u W I r := by
  obtain ⟨K,hK,hp⟩ := h
  exact ⟨K,hK.initial hu,hp.weaken he⟩

theorem WithinCuts.includeGraph {K : List (Arc d)} (h : WithinCuts K W p q α w B) (he : K ⊆ G) :
    WithinCuts G W p q α w B := by
  have hu := h.project (f := id) (G := G) (fun _ ha => he ha)
  have hi : Travel.relabel id = (id : Arc d → Arc d) := by
    funext e
    rfl
  simpa only [hi,List.map_id,id_eq] using hu

namespace Unraised

theorem local_cover :
    ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (W : Finset (Fin d)) (p q : ℕ)
      (α : Row d) (w : List (Arc d)) (L s B r T : ℕ),
      d ≤ L → G.length ≤ L → BoundUpdates G L →
      Walk G p w q → Legal W α w → (∀ i ∈ W, α i ≤ s) → 2 ≤ r →
      (∃ K, K ⊆ G ∧ K.length ≤ G.length ∧ w ⊆ K ∧
        LocalProjection K W (Unraised G W p α B w) r) →
      Travel.Below (Unraised G W p α T w) α w (selectionCost c r (d+1) (L+s+B)) := by
  obtain ⟨c,hc⟩ := local_visits
  refine ⟨c,?_⟩
  intro d G W p q α w L s B r T hd hl hv hw hx hs hr hp
  obtain ⟨x,y,hp',hq',hy,he,_⟩ := Travel.paid hw hv hx 0
  have hb : Travel.Below (Unraised G W p α B w) (marking x) w B := by
    intro u v h i hi
    rw [show marking x i = α i from he i (inside hi)]
    exact bounded u v h i hi
  have h₁ : ∀ i ∈ W, x.stock i ≤ s := fun i hi =>
    Int.ofNat_le.mp ((he i hi).trans_le (hs i hi))
  obtain ⟨g,hg,hl',hu,hp⟩ := hp
  have hh := hc g W _ _ _ _ L s B r hd (hl'.trans hl) (fun _ h => hv _ (hg h)) inside
    (hy.restrict hu) h₁ hb hr hp
  obtain ⟨K,ps,hk,_,_,h₀⟩ := hh.includeGraph hg
  have h₂ : Unraised G W p α T w ⊆ K := by
    rw [hp'] at hk
    exact remaining hk (.nil _) inside (Finset.Subset.refl _)
      (fun i hi => by simpa only [effect_nil,add_zero] using he i hi)
  intro u v h i hi
  rw [← he i (inside hi)]
  exact h₀ _ _ h _ (h₂ hi)

end Unraised

theorem local_peaks :
    ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (W : Finset (Fin d)) (p q : ℕ)
      (α : Row d) (w : List (Arc d)) (L s B r T : ℕ),
      d ≤ L → G.length ≤ L → BoundUpdates G L →
      Walk G p w q → Legal W α w → (∀ i ∈ W, α i ≤ s) → 2 ≤ r →
      RouteProjection G p w W (Unraised G W p α B w) r →
      WithReturns G W p α w (Unraised G W p α T w) (selectionCost c r (d+1) (L+s+B)) := by
  obtain ⟨c,hc⟩ := Unraised.local_cover
  refine ⟨c,?_⟩
  intro d G W p q α w L s B r T hd hl hv hw hx hs hr hp
  obtain ⟨K,hK,hp⟩ := hp
  refine ⟨hc G W p q α w L s B r T hd hl hv hw hx hs hr
    ⟨K,hK.graph,hK.size,hK.word,hp⟩,?_⟩
  rintro u v k rfl hu g hreturn
  have h' : LocalProjection K W (Unraised G W p α B (u++g)) r := by
    rw [Unraised.same hu hreturn]
    exact hp.weaken (Unraised.earlier v)
  have hg : u++g ⊆ K := by
    intro _ he
    rcases List.mem_append.mp he with he | he
    · exact hK.word (List.mem_append.mpr (.inl he))
    exact hK.loops u v k rfl hu g hreturn.trace he
  have hb := hc G W p k α (u++g) L s B r T hd hl hv (hu.append hreturn.trace)
    ((legal_cut hx).1.append hreturn.legal) hs hr ⟨K,hK.graph,hK.size,hg,h'⟩
  rw [Unraised.same hu hreturn] at hb
  intro a b h i hi
  have ht := hb (u++a) b (by rw [h,List.append_assoc]) i (Unraised.earlier v hi)
  rwa [effect_append,← add_assoc] at ht

end VASS.Ordinary.Raw.Terminal
