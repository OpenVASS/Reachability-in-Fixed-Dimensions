import Proofs.Upper.LowGroups.Select

namespace VASS.Ordinary.Travel

variable {d p L H B n q r k T : ℕ} {G u v w t z y : List (Arc d)}
  {S : Finset (Fin d)} {x : Row d} {D : Lift d} {J : Type}

namespace Pricing

variable {Q : Query d J} {A : J → Arc d → ℤ}
  {bs cs zs : List (List (Arc d))}

theorem low_groups : LowGroups := by
  intro d J inst Q L H w hQ hw hl
  obtain ⟨u,v,rfl,ha⟩ := hl
  obtain ⟨c,hr,hi⟩ := hw.1.rotate
  have hc : (v ++ u).Perm (u ++ v) := List.perm_append_comm
  obtain ⟨D,ht,hb,hv,he⟩ := lift_access Q.graph c (v ++ u) Q.guard _ L L H
    hQ.edges hQ.updates hr.trace hr.legal hr.zero ha
  let A := fun j => Q.test j ∘ relabel D.control
  have hm : Limited D.graph A L := fun j _ e => hQ.tests j _ (ht.projects _ e)
  have hz : Restores Q.guard D.word := by
    intro i e
    rw [← effect_relabel D.control,ht.word,hr.zero i e]
  have hp (j : J) : 0 ≤ reading (A j) D.word := by
    rw [show A j = Q.test j ∘ relabel D.control from rfl,← reading_map,ht.word,reading_perm _ hc]
    exact hw.2 j
  obtain ⟨bs,hperm,hg⟩ := weak_blocks D.graph D.word D.base Q.guard A _ L hb hv hm ht.trace hz hp
  let bs' := bs.map (List.map (relabel D.control))
  have hbs : ∀ b ∈ bs', WeakBlock Q.graph Q.guard Q.test (lowSize d L H (Fintype.card J)) b := by
    intro b e
    obtain ⟨g,h,rfl⟩ := List.mem_map.mp e
    exact (hg _ h).project ht
  refine ⟨bs',⟨hc.symm.trans ?_,hbs,?_⟩⟩
  · unfold bs'
    rw [← ht.word,← List.map_flatten]
    exact hperm.map _
  intro q hq zs hs hl r
  rw [← hc.length_eq] at hl
  obtain ⟨z,hsz,hpz⟩ := selected ht hv he hr.zero hg hq hs hl r
  obtain ⟨y,hy,hpy⟩ := hi _ hsz q hq
  have eq := combine hc hpz hpy
  rw [hc.length_eq] at eq
  exact ⟨y,⟨hy,fun j => mixture_pos (hw.2 j) (WeakBlock.pos hbs hs j) eq⟩,eq⟩

end Pricing

end VASS.Ordinary.Travel
