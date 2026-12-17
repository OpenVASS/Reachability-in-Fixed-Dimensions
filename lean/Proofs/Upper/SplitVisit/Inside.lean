import Statements.SplitVisit
import Proofs.Upper.Components.Split
import Proofs.Upper.VisitRule.Rank

namespace VASS.Ordinary

variable {d p q L M i : ℕ} {G H w u v : List (Arc d)} {x y z : Config d} {a e : Arc d}
    {J K : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

theorem Slot.travel (h : Slot G J) (hp : J.instanceOf.control p)
    (hq : J.instanceOf.control q) : ReachControl G p q := by
  obtain ⟨w,hw⟩ := Instance.traffic h.strong hp hq
  exact ⟨_,hw.mono h.sub⟩

theorem Slot.both (h : Slot G J) (he : e ∈ J.graph) :
    ReachControl G J.start.pc e.src ∧ ReachControl G e.src J.finish.pc ∧
      ReachControl G e.dst e.src := by
  have hs : J.instanceOf.control e.src := .inr (.inr ⟨_,he,.inl rfl⟩)
  have ht : J.instanceOf.control e.dst := .inr (.inr ⟨_,he,.inr rfl⟩)
  exact ⟨h.travel (.inl rfl) hs,h.travel hs (.inr (.inl rfl)),h.travel ht hs⟩

theorem Itinerary.before (h : Itinerary js bs x w y) (hs : ∀ J ∈ js, Slot G J)
    (hb : bs ⊆ G) (hk : K ∈ js) (he : e ∈ K.graph) :
    ReachControl G x.pc e.src := by
  induction h with
  | last J =>
    obtain rfl := List.mem_singleton.mp hk
    exact ((hs _ List.mem_cons_self).both he).1
  | @step J js bs a x w y hf h ih =>
    have hj := hs _ List.mem_cons_self
    obtain ⟨ha,hb⟩ := List.cons_subset.mp hb
    rcases List.mem_cons.mp hk with rfl | hk
    · exact (hj.both he).1
    · have h₁ := (hj.word.append (Run.single ha hf)).walk
      exact ReachControl.trans ⟨_,h₁⟩
        (ih (fun _ hm => hs _ (List.mem_cons_of_mem _ hm)) hb hk)

theorem before_bridge (hw : Walk G x.pc w y.pc) (he : e ∈ w) (hf : a.Fires y z) :
    ReachControl G e.src a.src := by
  obtain ⟨u,v,_,_,hv⟩ := hw.at_source he
  rw [← hf.1]
  exact ⟨e::v,.cons (hw.subset he) hv⟩

theorem after_bridge (hw : Walk G x.pc w y.pc) (he : e ∈ w) (hf : a.Fires z x) :
    ReachControl G a.dst e.src := by
  obtain ⟨u,v,_,hu,_⟩ := hw.at_source he
  rw [← hf.2.1]
  exact ⟨u,hu⟩

end VASS.Ordinary
