import Proofs.Upper.Approximate.Circuit

namespace VASS.Ordinary.Travel

variable {d p q V L A M B : ℕ} {G H w u v : List (Arc d)} {S F U : Finset (Fin d)}
    {x : Row d} {D : Lift d} {z y : Config d}
variable {C : Finset (Fin d)} {E n m : ℕ} {t g : List (Arc d)}

theorem Tracks.effect (h : Tracks D G p w F x) : Ordinary.effect D.word = Ordinary.effect w :=
  (effect_relabel D.control _).symm.trans (congrArg Ordinary.effect h.word)

theorem Tracks.block (h : Tracks D G p w F x) (hg : Block D.graph C B g) :
    Block w C B (g.map (relabel D.control)) := by
  have he := relabel_block D.control hg
  refine { he with sub := ?_ }
  rw [← h.word]
  exact List.map_subset _ (hg.sub.trans h.support)

theorem approximate_return : ApproximateReturn := by
  intro d G p w S C x L V M E hl hv hs hw hx
  let F := S.filter fun i => x i ≤ M
  have hf : F ⊆ S := Finset.filter_subset ..
  have hm : ∀ i ∈ F, x i ≤ M := fun _ hi => (Finset.mem_filter.mp hi).2
  obtain ⟨D,ht,hl',hv',he⟩ := lift_access G p w F x L V M hl hv hw.trace
    (fun _ _ e i hi => hw.legal _ _ e i (hf hi))
    (fun i hi => hw.zero i (hs (hf hi))) hm
  have hz : Restores C D.word := fun i hi => by rw [ht.effect,hw.zero i hi]
  obtain ⟨⟨bs,hp,hb⟩,⟨t,hc,_,hs'⟩⟩ := small_circulations D.graph D.base D.word C _ V
    hl' hv' ht.trace hz
  let k := rounds d L V M E * (2*endSize d L V M+1)
  have hsupp := ht.block (hc.copies k)
  refine ⟨multiplier_pos ..,bs.map (List.map (relabel D.control)),
    (copies t k).map (relabel D.control),?_,?_,hsupp.sub,hsupp.zero,?_⟩
  · rw [← ht.word,← List.map_flatten]
    exact hp.map _
  · rw [List.length_map]
    exact small_cost hc.length
  intro b hb'
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hb'
  obtain ⟨u,hu,hn,hi⟩ := ht.circuit hv' he (hf.trans hs) hc (ht.support.trans hs') (hb _ hg) E
  have hn' : (u.map (relabel D.control)).length ≤ returnSize d L V M E := by simpa using hn
  refine ⟨ht.block (hb _ hg),_,(ht.project hu).more hv hn' ?_,hn',?_⟩
  · exact fun i hi => (hx i hi).imp_left (fun h => Finset.mem_filter.mpr ⟨hi,h⟩)
  · have hh := hi.map (relabel D.control)
    rw [List.map_append,copies_map g] at hh
    exact hh

end VASS.Ordinary.Travel
