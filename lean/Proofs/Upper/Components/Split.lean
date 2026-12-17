import Proofs.Upper.Components.Itinerary

namespace VASS.Ordinary

variable {d : ℕ} {G w u : List (Arc d)} {a : Arc d} {p q r : ℕ}
    {x y z : Config d} {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

theorem ComponentRoute.make (hi : Itinerary js bs x w y)
    (hj : ∀ J ∈ js, Slot G J) (hb : bs ⊆ G)
    (hs : ∀ a ∈ bs, ¬ReachControl G a.dst a.src) (hn : bs.Nodup) :
    ComponentRoute G x w y js bs :=
  ⟨hi,hj,hb,hs,hn,hi.length,hi.length.le.trans (Nat.succ_le_succ (clamp_length hn hb))⟩

theorem ComponentRoute.internal (h : ComponentRoute G y w z (J::js) bs)
    (ha : a ∈ G) (hf : a.Fires x y) (hr : ReachControl G a.dst a.src) :
    ComponentRoute G x (a::w) z (J.prepend x a::js) bs := by
  refine .make (h.itinerary.prepend x a) ?_ h.bridges h.separates h.distinct
  intro K hk
  rcases List.mem_cons.mp hk with rfl | hk
  · rw [h.itinerary.start] at hf
    exact (h.slots _ List.mem_cons_self).prepend ha hf hr
  · exact h.slots _ (List.mem_cons_of_mem _ hk)

theorem ComponentRoute.external (h : ComponentRoute G y w z js bs)
    (ha : a ∈ G) (hf : a.Fires x y) (hr : ¬ReachControl G a.dst a.src) (hw : Run G y w z) :
    ComponentRoute G x (a::w) z (Slot.atPoint G x::js) (a::bs) := by
  refine .make (.step hf h.itinerary) ?_ (List.cons_subset.mpr ⟨ha,h.bridges⟩) ?_ ?_
  · intro K hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact Slot.atPoint_slot _ _
    · exact h.slots _ hk
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hr
    · exact h.separates _ hb
  · refine List.nodup_cons.mpr ⟨?_,h.distinct⟩
    intro hb
    obtain ⟨_,_,_,hu,_⟩ := hw.walk.at_source (h.itinerary.bridges hb)
    rw [hf.2.1] at hu
    exact hr ⟨_,hu⟩

theorem Run.route (h : Run G x w y) :
    ∃ J js bs, ComponentRoute G x w y (J::js) bs := by
  induction h with
  | nil x =>
    refine ⟨Slot.atPoint G x,[],[],.make (.last _) ?_ (List.nil_subset _) ?_ .nil⟩
    · simpa using Slot.atPoint_slot G x
    · simp
  | @cons x y z a w ha hf hw ih =>
    obtain ⟨J,js,bs,ht⟩ := ih
    by_cases hr : ReachControl G a.dst a.src
    · exact ⟨_,_,_,ht.internal ha hf hr⟩
    · exact ⟨_,_,_,ht.external ha hf hr hw⟩

theorem component_split : ComponentSplit := by
  intro d G x w y hw
  obtain ⟨J,js,bs,h⟩ := hw.route
  exact ⟨J::js,bs,h⟩

end VASS.Ordinary
