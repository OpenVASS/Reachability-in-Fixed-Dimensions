import Proofs.Upper.Mixed.Guard

namespace VASS.Ordinary.Raw.Exchange

open Plane Store
variable {d p q r b t L M N T B Q K n m : ℕ} {G H W R w u v c : List (Arc d)}
    {x y z : Config d} {i j : Fin d} {a e : Arc d} {X Y Z : Row d}
    {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

theorem bridge_eq (hw : Walk G p w q) (ha : a ∈ w) (he : e ∈ w)
    (h₁ : ¬ReachControl G a.dst a.src) (h₂ : ¬ReachControl G e.dst e.src)
    (h : SameComponent G a.src e.src) : a = e := by
  obtain ⟨s,t,rfl,hs,ht⟩ := hw.at_source ha
  rcases List.mem_append.mp he with he|he
  · obtain ⟨_,_,_,_,hr⟩ := hs.at_source he
    exact False.elim (h₂ (ReachControl.trans ⟨_,hr⟩ h.1))
  rcases List.mem_cons.mp he with rfl|he
  · rfl
  obtain ⟨_,_,_,hr,_⟩ := ht.at_source he
  exact False.elim (h₁ (ReachControl.trans ⟨_,hr⟩ h.2))

theorem slot_prefix (hi : Itinerary js bs x w y) (hj : J ∈ js) (hw : Run G x w y)
    (h : ∀ A ∈ js, Run G A.start A.word A.finish) :
    ∃ u, Run G x u J.start := by
  induction hi with
  | last => obtain rfl := List.mem_singleton.mp hj;exact ⟨[],.nil _⟩
  | @step A js bs a z w y ha _ ih =>
    rcases List.mem_cons.mp hj with rfl|he
    · exact ⟨[],.nil _⟩
    have hA := h _ List.mem_cons_self
    have hg := hw.subset (List.mem_append_right _ List.mem_cons_self)
    have hu := hA.append (Run.single hg ha)
    have ht : Run G z w y := Run.cut_unique (u := A.word ++ [a]) (by simpa using hw) hu
    obtain ⟨u,hv⟩ := ih he ht (fun _ g => h _ (List.mem_cons_of_mem _ g))
    exact ⟨_,hu.append hv⟩

theorem bridge_source (hw : Run G x w y) (ha : a ∈ w) :
    ∃ u v z, w = u ++ v ∧ Run G x u z ∧ z.pc = a.src := by
  obtain ⟨s,t,rfl⟩ := List.append_of_mem ha
  obtain ⟨z,hu,hv⟩ := hw.cut
  exact ⟨s,a::t,z,rfl,hu,(Walk.cons_iff.mp hv.walk).1⟩

end VASS.Ordinary.Raw.Exchange
