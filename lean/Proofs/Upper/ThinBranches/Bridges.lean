import Statements.ThinBranches
import Proofs.Upper.PrivateStore.Support
import Proofs.Upper.SplitVisit.Inside
import Proofs.Upper.Mixed.Budget

/-! All bridges traversed on a subinterval, in either direction,
come from the same bounded list. Retaining the return walks at
visited positions preserves this list. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Linear Linear.Ordered Linear.Grouping Store Exchange

variable {d r p q P L N U B M : ℕ} {G K w u v : List (Arc d)} {x y z : Config d}
  {H : Space d} {F Z J : Journey d} {i : Fin d} {W : Finset (Fin d)}
  {js : List (Journey d)} {bs : List (Arc d)} {a : Arc d}

namespace FewBridges

theorem limit (L : ℕ) : bridgeLimit L = Exchange.count L := rfl

theorem sub (h : FewBridges G w P) (hu : u ⊆ w) : FewBridges G u P := by
  obtain ⟨bs,hl,he⟩ := h
  exact ⟨bs,hl,fun _ ha => he _ (hu ha)⟩

theorem reverse (h : FewBridges G w P) : FewBridges (back G) (back w) P := by
  obtain ⟨bs,hl,he⟩ := h
  refine ⟨back bs,by simpa [back] using hl,?_⟩
  intro a ha hn
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  apply List.mem_map.mpr
  refine ⟨b,List.mem_reverse.mpr (he b (List.mem_reverse.mp hb) ?_),rfl⟩
  rintro ⟨u,hu⟩
  exact hn ⟨_,hu.reverse⟩

theorem visits (h : FewBridges G w P) (ht : ComponentRoute G x w y js bs) :
    js.length ≤ bridgeLimit (d+P) := by
  obtain ⟨l,hl,he⟩ := h
  have hs : bs ⊆ l := fun _ ha => he _ (ht.itinerary.bridges ha) (ht.separates _ ha)
  rw [ht.length]
  exact (Nat.succ_le_succ (clamp_length ht.distinct hs)).trans hl

theorem occurs (ht : Itinerary js bs x w y) (hs : ∀ J ∈ js, Slot G J)
    (ha : a ∈ w) (hn : ¬ReachControl G a.dst a.src) : a ∈ bs := by
  have hh {J : Journey d} (h : Slot G J) (he : a ∈ J.word) :=
    hn (h.both (h.run.subset he)).2.2
  induction ht with
  | last => exact (hh (hs _ List.mem_cons_self) ha).elim
  | step _ _ ih =>
    rcases List.mem_append.mp ha with ha | ha
    · exact (hh (hs _ List.mem_cons_self) ha).elim
    rcases List.mem_cons.mp ha with rfl | ha
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih (fun _ h => hs _ (List.mem_cons_of_mem _ h)) ha)

theorem support (h : RouteSupport G x.pc w K) (ht : ComponentRoute G x w y js bs)
    (hl : js.length ≤ Exchange.count (d+P)) : FewBridges K w P := by
  refine ⟨bs,by rwa [← ht.length,limit],?_⟩
  intro e he hn
  apply occurs ht.itinerary ht.slots he
  rintro ⟨u,hu⟩
  have hw := (ht.itinerary.run (fun _ h => (ht.slots _ h).word) ht.bridges).walk
  obtain ⟨l,m,eq,ha,_⟩ := hw.at_source he
  have hc := (Walk.single (hw.subset he)).append hu
  have hs := h.loops l (e::m) _ eq ha _ hc
  exact hn ⟨_,Exchange.restrict_walk hu (List.subset_of_cons_subset hs)⟩

end FewBridges
end VASS.Ordinary.Raw.Terminal.Outer
