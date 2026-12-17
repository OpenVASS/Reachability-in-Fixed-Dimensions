import Statements.MiddleList
import Proofs.Upper.SplitVisit.Inside
import Proofs.Upper.ThinStore.Middle

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Linear.Grouping

variable {d L B M U X : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {F Z W : Journey d} {H K : Space d} {J : Finset (Fin d)} {i : Fin d}
  {s t : Chain d}


variable {l r P D : ℕ} {A : Middle d} {T : Track d l} {C : Spine d l r}
  {js : List (Journey d)} {bs : List (Arc d)}

variable {e : Arc d}

theorem find_visit (hi : Itinerary js bs x w y) (he : e ∈ w) (hn : e ∉ bs) :
    ∃ W ∈ js, e ∈ W.word := by
  induction hi with
  | last J => exact ⟨_,List.mem_cons_self,he⟩
  | @step J js bs a x w y hf hi ih =>
    rcases List.mem_append.mp he with h | h
    · exact ⟨_,List.mem_cons_self,h⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact (hn List.mem_cons_self).elim
    obtain ⟨K,hK,hk⟩ := ih h (fun he => hn (List.mem_cons_of_mem _ he))
    exact ⟨K,List.mem_cons_of_mem _ hK,hk⟩

theorem internal_cycle (hs : Slot G W) (he : e ∈ W.graph)
    (hw : Walk G e.src w e.src) : Walk W.graph e.src w e.src := by
  have hp : W.instanceOf.control e.src := .inr (.inr ⟨e,he,.inl rfl⟩)
  have h : SameComponent G W.start.pc e.src := ⟨(hs.both he).1,hs.travel hp (.inl rfl)⟩
  refine (Slot.inside_walk hw h h).mono ?_
  intro a ha
  obtain ⟨ha,h₁,h₂⟩ := Slot.inside_mem.mp ha
  exact hs.full _ ha h₁ h₂

theorem entire_span (ht : ComponentRoute G x w y (List.ofFn T.visit) bs) (hg : G ⊆ w) :
    jointSpace T.visit = cycleSpace G := by
  apply le_antisymm
  · apply iSup_le
    intro k
    exact cycleSpace_mono (ht.slots _ (List.mem_ofFn.mpr ⟨k,rfl⟩)).sub
  apply Submodule.span_le.mpr
  rintro _ ⟨c,⟨⟨p,hp⟩,hne,_⟩,rfl⟩
  cases c with
  | nil => exact (hne rfl).elim
  | cons e v =>
    obtain ⟨rfl,he,hv⟩ := Walk.cons_iff.mp hp
    have hn : e ∉ bs := fun hb => ht.separates _ hb ⟨_,hv⟩
    obtain ⟨J,hj,he⟩ := find_visit ht.itinerary (hg he) hn
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hj
    have hs := ht.slots _ hj
    have hk := internal_cycle hs (hs.run.subset he) hp
    exact (le_iSup (fun k => cycleSpace (T.visit k).graph) k) (closed_space hk)

end VASS.Ordinary.Raw.Terminal
