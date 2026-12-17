import Proofs.Upper.VisitWord.AtCut

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {J : Journey d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}
variable {n j : ℕ} {m₀ m₁ m₂ m₃ : List (Stock d)} {α₀ v₀ v₁ : Stock d}

variable {C D' : Visit d L} {cs ds us vs : List (Visit d L)}
    {js : List (Journey d)} {bs : List (Arc d)}

theorem Visits.route (hv : BoundUpdates G L) (hl : ∀ J, Slot G J → J.graph.length ≤ L)
    (hr : Itinerary js bs x w y) (hs : ∀ J ∈ js, Slot G J) (hb : bs ⊆ G)
    (hu : Run G A.start u x) (he : A.word = u++w)
    (hm : OfferedList G A u.length A.word.length m₀) :
    ∃ cs : List (Visit d L), Visits G A u.length (A.word.length+1) cs ∧
      cs.length = js.length ∧ cs.flatMap Visit.moves = m₀ := by
  induction hr generalizing u m₀ with
  | last J =>
    have hj := hs _ List.mem_cons_self
    have hx : A.word.length = u.length + J.word.length := by rw [he,List.length_append]
    rw [hx] at hm ⊢
    obtain ⟨C,hc⟩ := Visit.valid (v := []) hj (hl _ hj) (fun _ h => hv _ (hj.sub h))
      hu (by simpa using he) hm
    refine ⟨[⟨_,_,C,m₀⟩],.cons hc (.nil _),rfl,?_⟩
    simp
  | @step J js bs e x w y hf _ ih =>
    have hj := hs _ List.mem_cons_self
    obtain ⟨ha,hb⟩ := List.cons_subset.mp hb
    have hx : u.length+J.word.length < A.word.length := by
      rw [he,List.length_append,List.length_append,List.length_cons]
      omega
    obtain ⟨m₁,m₂,rfl,h₁,h₂⟩ := hm.divide (Nat.le_add_right ..) hx
    obtain ⟨C,hc⟩ := Visit.valid (v := e::w) hj (hl _ hj) (fun _ h => hv _ (hj.sub h))
      hu (by rw [he,List.append_assoc]) h₁
    have hu' := (hu.append hj.word).append (Run.single ha hf)
    have hx' : ((u++J.word)++[e]).length = u.length + J.word.length + 1 := by simp [Nat.add_assoc]
    obtain ⟨cs,hcs,hcount,hcm⟩ := ih (fun _ h => hs _ (List.mem_cons_of_mem _ h)) hb
      hu' (by simp [he]) (by rwa [hx'])
    rw [hx'] at hcs
    refine ⟨⟨_,_,C,m₁⟩::cs,.cons hc hcs,by simp [hcount],?_⟩
    simp [hcm]

theorem visit_word : VisitWord := by
  intro d G A L hr hv hl m hm
  obtain ⟨js,bs,h⟩ := component_split _ _ _ _ hr
  obtain ⟨cs,hcs,hcount,hcm⟩ := Visits.route hv hl h.itinerary h.slots h.bridges
    (A := A) (.nil _) (by simp) hm
  exact ⟨cs,hcs,hcount.le.trans h.count,hcm⟩

end VASS.Ordinary.Raw.Terminal
