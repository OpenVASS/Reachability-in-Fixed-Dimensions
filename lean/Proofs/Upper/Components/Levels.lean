import Proofs.Upper.Components.Project
import Proofs.Upper.GroupProduct.Levels

namespace VASS.Ordinary.Journey
open Linear Linear.Ordered Linear.Grouping

variable {d Q E : ℕ} {G w : List (Arc d)} {J : Journey d} {p : ℕ}
    {x y : Config d} {K : Space d} {r : Representatives d}

theorem port_levels {js : List (Journey d)} {bs : List (Arc d)}
    (hl : Levels G K r E) (hi : Itinerary js bs x w y)
    (he : liftMark x.stock - r x.pc ∈ K) (hv : ∀ J ∈ js, Slot G J) (hb : bs ⊆ G) :
    ∀ J ∈ js, liftMark J.start.stock - r J.start.pc ∈ K ∧
      liftMark J.finish.stock - r J.finish.pc ∈ K := by
  induction hi with
  | last J =>
    intro L h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨he,hl.run he (hv _ List.mem_cons_self).word⟩
  | step hf _ ih =>
    intro L h
    have hout := hl.run he (hv _ List.mem_cons_self).word
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨he,hout⟩
    obtain ⟨ha,hb⟩ := List.cons_subset.mp hb
    exact ih (hl.run hout (Run.single ha hf))
      (fun _ h => hv _ (List.mem_cons_of_mem _ h)) hb L h

theorem projected {H : List (Arc d)} (hs : Slot H J) (he : Embedded G Q J)
    (hl : Levels H K r E) (hi : liftMark J.start.stock - r J.start.pc ∈ K)
    (ho : liftMark J.finish.stock - r J.finish.pc ∈ K) : J.Projected G Q K E := by
  obtain ⟨t,ht⟩ := he.2.2.2
  refine ⟨he,project_strong hs.strong Q,project_run (J := J) Q hs.run,
    ⟨r ∘ t,⟨fun i => hl.bounded _,?_⟩,?_,?_⟩,project_exact he⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    simp only [Function.comp_apply,Store.project,ht b.src (Or.inr (Or.inr ⟨_,hb,Or.inl rfl⟩)),
      ht b.dst (Or.inr (Or.inr ⟨_,hb,Or.inr rfl⟩))]
    exact hl.edges b (hs.sub hb)
  · rw [Function.comp_apply,ht J.start.pc (Or.inl rfl)];exact hi
  · rw [Function.comp_apply,ht J.finish.pc (Or.inr (Or.inl rfl))];exact ho

theorem installed_components : InstalledComponents := by
  intro d W H r f Q E T h
  obtain ⟨u,hu,he⟩ := h.stored.lift
  obtain ⟨js,bs,hc⟩ := component_split _ _ _ _ hu
  refine ⟨u,js,bs,he,hc,hc.count.trans (Nat.succ_le_succ h.length),?_,
    fun _ ha => Store.edge_facts (hc.bridges ha)⟩
  intro J hj
  have hs := hc.slots J hj
  obtain ⟨hi,ho⟩ := port_levels h.levels hc.itinerary h.entry hc.slots hc.bridges J hj
  exact projected hs (hs.embedded h.stored.sign) h.levels hi ho

end VASS.Ordinary.Journey
