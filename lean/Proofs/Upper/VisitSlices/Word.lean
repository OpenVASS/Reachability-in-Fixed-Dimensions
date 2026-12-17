import Proofs.Upper.VisitSlices.Pool

/-! First follow the component itinerary with empty movement lists.
Any offered movements can subsequently be assigned on a chosen subinterval. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping

variable {d P a b c i j k T L : ℕ} {G u v w : List (Arc d)} {C : Chunk d}
  {J : Journey d} {x y : Config d} {D E : Visit d P} {cs ds es : List (Visit d P)}
  {m : List (Stock d)} {W : Finset (Fin d)}

theorem pool_route {js : List (Journey d)} {bs : List (Arc d)}
    (hv : BoundUpdates G P) (hl : ∀ J ∈ js, J.graph.length ≤ P)
    (hr : Itinerary js bs x w y) (hs : ∀ J ∈ js, Slot G J) (hb : bs ⊆ G)
    (hu : Run G C.start u x) (he : C.word = u++w) :
    ∃ cs : List (Visit d P), Visits G C u.length (C.word.length+1) cs ∧
      cs.length = js.length ∧ PoolsAt G C cs := by
  induction hr generalizing u with
  | last J =>
    have hj := hs _ List.mem_cons_self
    have hx : C.word.length = u.length + J.word.length := by rw [he,List.length_append]
    rw [hx]
    obtain ⟨Q,hq,hp⟩ := pool_segment (C := C) (v := []) hj (hl _ List.mem_cons_self)
      (fun _ h => hv _ (hj.sub h)) hu (by simpa using he) (.nil (Nat.le_add_right ..))
    exact ⟨[⟨_,_,Q,[]⟩],.cons hq (.nil _),rfl,.cons hp .nil⟩
  | @step J js bs e x w y hf _ ih =>
    have hj := hs _ List.mem_cons_self
    obtain ⟨ha,hb⟩ := List.cons_subset.mp hb
    obtain ⟨Q,hq,hp⟩ := pool_segment (C := C) (v := e::w) hj (hl _ List.mem_cons_self)
      (fun _ h => hv _ (hj.sub h)) hu (by rw [he,List.append_assoc]) (.nil (Nat.le_add_right ..))
    have hu' := (hu.append hj.word).append (Run.single ha hf)
    have hx : ((u++J.word)++[e]).length = u.length + J.word.length + 1 := by simp [Nat.add_assoc]
    obtain ⟨cs,hcs,hcount,hpool⟩ := ih (fun _ h => hl _ (List.mem_cons_of_mem _ h))
      (fun _ h => hs _ (List.mem_cons_of_mem _ h)) hb
      hu' (by simp [he])
    rw [hx] at hcs
    exact ⟨⟨_,_,Q,[]⟩::cs,.cons hq hcs,by simp [hcount],.cons hp hpool⟩

theorem pool_components (hr : Run G C.start C.word C.finish) (hv : BoundUpdates G P)
    (hl : ∀ J, Slot G J → J.graph.length ≤ P) :
    ∃ cs : List (Visit d P), Visits G C 0 (C.word.length+1) cs ∧
      cs.length ≤ G.length+1 ∧ PoolsAt G C cs := by
  obtain ⟨js,bs,h⟩ := component_split _ _ _ _ hr
  obtain ⟨cs,hcs,hcount,hp⟩ := pool_route hv (fun _ hj => hl _ (h.slots _ hj))
    h.itinerary h.slots h.bridges
    (C := C) (.nil _) (by simp)
  exact ⟨cs,hcs,hcount.le.trans h.count,hp⟩

end VASS.Ordinary.Raw.Terminal.Outer
