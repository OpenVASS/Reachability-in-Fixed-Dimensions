import Proofs.Upper.MixedProjection.Extension
import Proofs.Upper.MixedProjection.Visits

/-! When the support is a single component, the whole word can be
stored at once. Keep the trimmed product and its component count,
which depends on the original alphabet bound. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Chunk d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {β : Stock d}
variable {b a g z M T N : ℕ}

variable {I D : Finset (Fin d)} {f : ℕ → ℕ}
variable {i : Fin d} {ξ η : Stocking d} {u v : List (Arc d)} {a' : Arc d}

theorem one_visit {js : List (Journey d)} {bs : List (Arc d)}
    (hr : ComponentRoute G x w y js bs) (hb : ReachControl G y.pc x.pc) :
    ∃ Z, Slot G Z ∧ Z.start = x ∧ Z.word = w ∧ Z.finish = y := by
  have hw := hr.itinerary.run (fun _ h => (hr.slots _ h).word) hr.bridges
  have hbs : bs = [] := by
    by_contra h
    obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨a,b,_,hu,hv⟩ := hw.walk.at_source (hr.itinerary.bridges he)
    obtain ⟨u,hr'⟩ := hb
    exact hr.separates e he ⟨_,(hv.append hr').append hu⟩
  subst bs
  obtain ⟨hi,hs,_⟩ := hr
  cases hi with
  | last Z => exact ⟨Z,hs _ List.mem_cons_self,rfl,rfl,rfl⟩

theorem mixed_access :
    ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (A : Chunk d) (L P s h U : ℕ),
      d ≤ L → P ≤ L → Alphabet G P → cycleSpace G ≤ H → A.Good G s h U →
      rankOn H A.after ≤ 1 → Cancels A.word A.after →
      ReachControl A.word A.finish.pc A.start.pc →
      ∃ (K : List (Arc d)) (f : ℕ → ℕ) (C : Chunk d), ∃ js bs,
        K.length ≤ (s+1)*elementary c L ∧ BoundUpdates K L ∧
        ExactMap G K f A.after ∧ C.forget f = A ∧ Run K C.start C.word C.finish ∧
        InactiveRows K C.start (A.waiting \ working (silentSpace H A.after) A.waiting) ∧
        ComponentRoute K C.start C.word C.finish js bs ∧ js.length ≤ elementary c L := by
  obtain ⟨c,hc⟩ := mixed_projection
  refine ⟨c,?_⟩
  intro d G H A L P s h U hd hp ha hg hu hD hm hback
  obtain ⟨js,bs,hr⟩ := component_split _ _ _ _ (hu.run.restrict (List.Subset.refl _))
  obtain ⟨X,hX,hx,hw,hy⟩ := one_visit hr hback
  have hsub : X.graph ⊆ X.word := by rw [hw]; exact hX.sub
  have hs : A.word ⊆ X.graph := by rw [← hw]; exact hX.run.subset
  have hc' : Cancels X.graph A.after := by
    obtain ⟨p,u,v,h₁,h₂,h₃,h₄⟩ := hm
    exact ⟨p,u,v,h₁.mono hs,h₂.mono hs,h₃,h₄⟩
  obtain ⟨i,hi,hsign⟩ := hc'.both
  have hG := hX.sub.trans hu.run.subset
  have hlen := (ha.2 A.word hu.run.subset X hX).1.trans hp
  have hv : BoundUpdates X.graph L := fun _ h i => (ha.1 _ (hG h) i).trans hp
  have hlim : Limited X.graph X.start X.word i s := by
    rw [hx,hw]
    exact fun _ _ _ he hw => hu.small _ hi _ _ _ he (hw.mono hG)
  obtain ⟨Z,f,hZ⟩ := hc X A.waiting i L s hd hlen hv hX.strong hX.run (visit_paid hX hsub)
    (hu.progress.1 hi) hsign hlim
  obtain ⟨he,hI⟩ := hZ.one_row hG hg hi hsign hD
  obtain ⟨js,bs,hroute,hcount,_⟩ := hZ.route
  let C : Chunk d := ⟨Z.start,Z.finish,Z.word,A.waiting,A.after⟩
  have hf : C.forget f = A := by
    rw [hx,hw,hy] at he
    unfold C Chunk.forget
    simp only [he.first,he.last,he.initial,he.final,he.word]
  exact ⟨Z.graph,f,C,js,bs,hZ.reduced.length,hZ.reduced.updates,he.toExactMap,hf,
    he.walk,hI,hroute,hcount⟩

end VASS.Ordinary.Raw.Terminal.Outer
