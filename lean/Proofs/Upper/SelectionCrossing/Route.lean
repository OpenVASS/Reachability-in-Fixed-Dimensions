import Proofs.Upper.SelectionCrossing.Miss

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G K w u v : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {J : Journey d} {P : Portion d} {ps : List (Portion d)}
    {Z : Finset (Fin d)} {t : List (Site d)} {i : Fin d}
    {js : List (Journey d)} {bs : List (Arc d)} {R : ℕ → ℕ} {n : ℕ} {e : Arc d}


theorem WordCut.choose (hv : BoundUpdates G L) (ha : Responsive A.waiting H)
    (hR : rankOn H A.waiting ≤ r+1)
    (hh : ∀ i ∈ A.waiting, Reaches (marking A.start) A.word i (R q))
    (hw : Itinerary js bs x w y) (hs : ∀ J ∈ js, Slot G J) (hg : bs ⊆ G)
    (hu : Run G A.start u x) (he : A.word = u ++ w) (hf : F ⊆ A.waiting)
    (hb : Travel.Below F (marking A.start) u (R p + L))
    (hF : rankOn H A.waiting ≤ r + rankOn H F) (hn : p + js.length * n ≤ q) :
    ∃ a b, p ≤ a ∧ b ≤ q ∧ a+n ≤ b ∧ Crosses G H A r (R a + L) (R b) := by
  induction hw generalizing u p F with
  | last J =>
    simp only [List.length_singleton,Nat.one_mul] at hn
    refine ⟨p,q,le_rfl,le_rfl,hn,u,[],J,F,by rwa [List.append_nil],hu,
      hs _ List.mem_cons_self,hf,hb,hF,?_⟩
    rwa [← he]
  | @step J js bs e x w y hfire _ ih =>
    rw [List.length_cons,Nat.succ_mul] at hn
    have hj := hs J List.mem_cons_self
    by_cases h : ∀ i ∈ A.waiting, Reaches (marking A.start) (u++J.word) i (R (p+n))
    · exact ⟨p,p+n,le_rfl,by omega,le_rfl,u,e::w,J,F,by rwa [List.append_assoc],
        hu,hj,hf,hb,hF,h⟩
    push Not at h
    obtain ⟨i,hi,hm⟩ := h
    obtain ⟨he',hg'⟩ := List.cons_subset.mp hg
    have h₁ := after_edge hm (hv e he' i)
    have h₂ := ha.rank (F := {i}) hi (Finset.mem_singleton_self i)
    have h₃ : Run G J.finish [e] x := .cons he' hfire (.nil _)
    obtain ⟨a,b,hab,hb',hn',hc⟩ := ih
      (fun _ h => hs _ (List.mem_cons_of_mem _ h)) hg' ((hu.append hj.word).append h₃)
      (by rw [he,List.append_assoc,List.append_assoc];rfl)
      (Finset.singleton_subset_iff.mpr hi) h₁ (by omega) (by omega)
    exact ⟨a,b,by omega,hb',hn',hc⟩

theorem visit_crossing : VisitCrossing := by
  intro d G H A L s h U r js bs R p q n hv ha hw hp he hc hs hh hn
  have h₁ : ∀ i ∈ A.waiting, Reaches (marking A.start) A.word i (R q) :=
    fun i hi => (ha.hits i (by simpa [Chunk.opened,he] using hi)).mono hh
  apply WordCut.choose hv hw hp h₁ hc.itinerary hc.slots hc.bridges
    (.nil _) rfl (Finset.Subset.refl _) _ (Nat.le_add_left ..) hn
  intro u v h i hi
  obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp h.symm
  rw [effect_nil,add_zero]
  exact Int.ofNat_le.mpr ((ha.entry i hi).trans (hs.trans (Nat.le_add_right _ L)))

end VASS.Ordinary.Raw.Terminal
