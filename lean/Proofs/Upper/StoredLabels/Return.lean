import Proofs.Upper.StoredLabels.Loops

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L V B U M p q n : ℕ} {G H w u v r c t : List (Arc d)} {x y z : Config d}
    {W F : Finset (Fin d)} {cs : List (List (Arc d))} {f : ℕ → ℕ}

namespace Closing

theorem stored (h : Closing G W x w cs M V) (k : Fin w.length)
    (hf : F ⊆ W) (hw : Walk (MultiStore.graph G B (units F)) p t z.pc)
    (he : t.map (Travel.relabel (MultiStore.control B (units F))) = w.take (k.val+1))
    (hr : Run G x (w.take (k.val+1)) (Placement.project (MultiStore.control B (units F)) z)) :
    ∃ b, Return (MultiStore.graph G B (units F)) W W (marking z) z.pc b ∧
      liftRow (effect b) = h.moves k := by
  have hk : k.val < cs.length := k.isLt.trans_le h.count.ge
  obtain ⟨r,hp⟩ := h.stack
  obtain ⟨s,hs⟩ := hp.take (k.val+1)
  obtain ⟨y,hy,hc⟩ := h.atCut _ _ (List.getElem?_eq_getElem hk)
  rw [hy.unique hr] at hc
  have ha := hs.relift hw he (fun _ e => MultiStore.edge e) (by
    intro i j b hb he' hz
    refine MultiStore.rigid hb he' ?_
    intro a ha
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
    rw [cost,Eliminate.pair_unit]
    exact hz _ (hf (Finset.mem_toList.mp hl)))
  obtain ⟨b,hb,he'⟩ := ha.2 cs[k.val] (by
    rw [List.take_succ_eq_append_getElem hk,List.getLast?_concat])
  refine ⟨b,⟨hb,(relabel_legal (f := MultiStore.control B (units F))).mp ?_,?_⟩,?_⟩
  · rw [he']
    exact hc.legal
  · intro i hi
    rw [← effect_relabel (MultiStore.control B (units F)),he']
    exact hc.zero _ hi
  · rw [← effect_relabel (MultiStore.control B (units F)),he']
    rfl

end Closing
end VASS.Ordinary.Raw.Terminal
