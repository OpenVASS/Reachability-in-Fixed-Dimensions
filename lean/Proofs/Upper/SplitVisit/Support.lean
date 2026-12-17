import Proofs.Upper.SplitVisit.Inside

namespace VASS.Ordinary

variable {d p q L M i : ℕ} {G H w u v : List (Arc d)} {x y z : Config d} {a e : Arc d}
    {J K : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

theorem Itinerary.locate (h : Itinerary js bs x w y) (hs : ∀ J ∈ js, Slot G J)
    (hb : bs ⊆ G) (hr : ∀ a ∈ bs, ¬ReachControl G a.dst a.src)
    (hk : K ∈ js) (he : e ∈ K.graph) (hm : e ∈ w) : e ∈ K.word := by
  induction h with
  | last J =>
    obtain rfl := List.mem_singleton.mp hk
    exact hm
  | @step J js bs a x w y hf h ih =>
    have hj := hs _ List.mem_cons_self
    have ht : ∀ K ∈ js, Slot G K := fun _ hm => hs _ (List.mem_cons_of_mem _ hm)
    have hno := hr a List.mem_cons_self
    have hb' := (List.cons_subset.mp hb).2
    have hn : e ≠ a := fun eq => by
      subst e;exact hno ((hs K hk).both he).2.2
    have hcut : e ∈ J.word ∨ e ∈ w := by
      simpa only [List.mem_append,List.mem_cons,hn,false_or] using hm
    rcases List.mem_cons.mp hk with rfl | hk
    · rcases hcut with hg | hg
      · exact hg
      · have hw := (h.run (fun _ hh => (ht _ hh).word) hb').walk
        have hback := (hj.both he).2.1
        rw [hf.1] at hback
        exact (hno ((after_bridge hw hg hf).trans hback)).elim
    · rcases hcut with hg | hg
      · have hgo := h.before ht hb' hk he
        rw [hf.2.1] at hgo
        exact (hno (hgo.trans (before_bridge hj.word.walk hg hf))).elim
      · exact ih ht hb' (fun _ h => hr _ (List.mem_cons_of_mem _ h)) hk hg

theorem ComponentRoute.local_words (h : ComponentRoute G x w y js bs) (hs : G ⊆ w) :
    ∀ J ∈ js, J.graph ⊆ J.word := fun _ hj _ he =>
  h.itinerary.locate h.slots h.bridges h.separates hj he (hs ((h.slots _ hj).sub he))

theorem Run.restrict (h : Run G x w y) (hs : w ⊆ H) : Run H x w y := by
  induction h with
  | nil => exact .nil _
  | cons _ hf _ ih =>
    obtain ⟨ha,hg⟩ := List.cons_subset.mp hs
    exact .cons ha hf (ih hg)

end VASS.Ordinary
