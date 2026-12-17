import Proofs.Upper.SplitVisit.Represent

namespace VASS.Ordinary

variable {d p q L M i : ℕ} {G H w u v : List (Arc d)} {x y z : Config d} {a e : Arc d}
    {J K : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

namespace Raw.Chain

open Journey

variable {s r : Chain d}

theorem itinerary (h : Itinerary js bs x w y) (hs : ∀ J ∈ js, Slot G J)
    (hb : bs ⊆ G) (he : ∀ J ∈ js, J.graph ⊆ J.word)
    (hl : G.length ≤ L) (hv : BoundUpdates G L) :
    ∃ s, Ready L s ∧ s.Represents G x y ∧ s.size = 2*bs.length+1 ∧
      ∀ i, (∀ J ∈ js, cycleRank J.graph < i) → above i s = 0 := by
  induction h with
  | last J =>
    obtain ⟨hr,hs⟩ := singleton (hs J List.mem_cons_self) (he J List.mem_cons_self) hl hv
    refine ⟨_,hr,hs,rfl,fun i hi => ?_⟩
    rw [above,if_neg (not_le.mpr (hi J List.mem_cons_self))]
  | @step J js bs a x w y hf h ih =>
    obtain ⟨ha,hb⟩ := List.cons_subset.mp hb
    obtain ⟨s,hr,hg,hm,hk⟩ := ih (fun _ h => hs _ (List.mem_cons_of_mem _ h)) hb
      (fun _ h => he _ (List.mem_cons_of_mem _ h))
    have h₁ := singleton (hs J List.mem_cons_self) (he J List.mem_cons_self) hl hv
    have h₂ := jump hf ha hv
    obtain ⟨hr',hg'⟩ := compose (compose h₁ h₂) (s := _) (r := s) ⟨hr,hg⟩
    refine ⟨_,hr',hg',?_,fun i hi => ?_⟩
    · rw [size,size,size,size,hm,List.length_cons]
      omega
    · rw [above,above,above,above,if_neg (not_le.mpr (hi J List.mem_cons_self)),
        hk i (fun _ h => hi _ (List.mem_cons_of_mem _ h))]

theorem split_bounded (hw : Run G x w y) (hl : G.length ≤ L) (hv : BoundUpdates G L) :
    ∃ s, Ready L s ∧ s.Represents G x y ∧ s.size ≤ 2*G.length+1 ∧
      ∀ i, (∀ J : Journey d, J.graph ⊆ G → J.instanceOf.stronglyConnected →
        cycleRank J.graph < i) → above i s = 0 := by
  have hsub : w.dedup ⊆ w := fun _ he => List.mem_dedup.mp he
  have hs : w.dedup ⊆ G := List.Subset.trans hsub hw.subset
  have hL := clamp_length (List.nodup_dedup w) hs
  have hv' : BoundUpdates w.dedup L := fun a ha => hv a (hs ha)
  have hw' := hw.restrict (H := w.dedup) (by intro a ha;exact List.mem_dedup.mpr ha)
  obtain ⟨js,bs,hr⟩ := component_split _ _ _ _ hw'
  obtain ⟨s,ht,hg,he,hk⟩ := itinerary hr.itinerary hr.slots hr.bridges
    (hr.local_words hsub) (hL.trans hl) hv'
  have := (clamp_length hr.distinct hr.bridges).trans hL
  exact ⟨s,ht,hg.enlarge hs,by omega,fun i hi => hk i fun J hJ =>
    hi J (List.Subset.trans (hr.slots J hJ).sub hs) (hr.slots J hJ).strong⟩

theorem split_visit : SplitVisit := by
  intro d G x y w L hw hl hv
  obtain ⟨s,ht,hg,he,_⟩ := split_bounded hw hl hv
  exact ⟨s,ht,hg,he⟩

end Raw.Chain
end VASS.Ordinary
