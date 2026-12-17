import Proofs.Upper.Return.Freeze

namespace VASS.Ordinary.Travel

variable {d p q V L A M B : ℕ} {G H w u v : List (Arc d)} {S F U : Finset (Fin d)}
    {x : Row d} {D : Lift d} {z y : Config d}

theorem Tracks.ends (ht : Tracks D G p w S x)
    (hl : D.graph.length ≤ L) (hv : BoundUpdates D.graph V)
    (hg : Legal S x w) (hz : Restores S w) (hm : ∀ i ∈ S, x i ≤ M)
    (hp : ∀ i ∈ D.live, Reaches x w i (shortSize d L V (M+1))) :
    Ends D x (shortSize d L V (M+1)) := by
  have he : Restores D.live D.word := by
    have hz' := hz
    rw [← ht.word] at hz'
    exact fun i hi => by rw [← effect_relabel D.control];exact hz' i (ht.live hi)
  have h : Legal D.live x D.word := by
    rw [← ht.word] at hg
    exact fun _ _ e i hi => relabel_legal.mp hg _ _ e i (ht.live hi)
  have hh : ∀ i ∈ D.live, Reaches x D.word i (shortSize d L V (M+1)) := by
    rw [← ht.word] at hp
    exact fun i hi => relabel_hit.mp (hp i hi)
  obtain ⟨u,hu,hl₁,hg₁,hd₁⟩ := deep ht.trace hl hv h hh
  have hb : (back D.graph).length ≤ L := by simpa using hl
  obtain ⟨v,hv,hl₂,hg₂,hd₂⟩ := deep ht.trace.reverse hb (reverse_update hv) (reversed he h)
    (fun i hi => reverse_hit (he i hi) (hh i hi))
  refine ⟨u,back v,hu,by simpa using hv.reverse,hl₁,by simpa using hl₂,hg₁,
    by simpa using hg₂,?_⟩
  intro i hi
  have := hm i (ht.live hi)
  have := hd₁ i hi
  have := hd₂ i hi
  rw [effect_back];omega

theorem lift_access : LiftAccess := by
  intro d G p w S x L V M hl hv hw hg hz hm
  obtain ⟨T,hT,U,hs,hb,he⟩ := ladder_gap hg L V M
  obtain ⟨D,ht,hu,hl',hv'⟩ := freeze hw hl hv hs hg hz hb
  subst U
  have h := ht.ends hl' hv' hg hz hm he
  have hm : storedSize d L T ≤ liftSize d L V M := stored_mono hT
  obtain ⟨u,v,hw₁,hw₂,hl₁,hl₂,hg⟩ := h
  exact ⟨D,ht,hl'.trans hm,hv',u,v,hw₁,hw₂,hl₁.trans (short_mono hm),
    hl₂.trans (short_mono hm),hg⟩

end VASS.Ordinary.Travel
