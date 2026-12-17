import Proofs.Upper.StripCells.Count
import Proofs.Upper.SlotRule.Sign

/-! For a weak sign we need injectivity only on the product
components encountered on this interval. Elsewhere the same row
may admit arbitrary positive and negative cycles. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Store Exchange

variable {d L M V N B p q r k n s h T : ℕ} {G K Q w u v l g : List (Arc d)}
    {W F D : Finset (Fin d)} {H : Space d} {x y z : Config d}
    {A C : Chunk d} {i j : Fin d} {f : ℕ → ℕ}
    {a b P : ℕ} {Y : Site d} {t : List (Site d)} {β : Stock d}

    {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

namespace Private

theorem on_route (ht : Itinerary js bs x w y) (hs : ∀ J ∈ js, Slot K J)
    (hb : bs ⊆ K) (hm : J ∈ js) :
    ReachControl K x.pc J.start.pc ∧ ReachControl K J.start.pc y.pc := by
  induction ht with
  | last Z =>
    obtain rfl := List.mem_singleton.mp hm
    exact ⟨⟨_,.nil _⟩,_,(hs _ List.mem_cons_self).word.walk⟩
  | @step Z js bs e z w y hf ht ih =>
    have hZ := hs _ List.mem_cons_self
    obtain ⟨he,hb⟩ := List.cons_subset.mp hb
    have hs' : ∀ J ∈ js, Slot K J := fun _ h => hs _ (List.mem_cons_of_mem _ h)
    have h := hZ.word.append (Run.single he hf)
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨⟨_,.nil _⟩,_,(h.append (ht.run (fun _ h => (hs' _ h).word) hb)).walk⟩
    obtain ⟨ht,ht'⟩ := ih hs' hb hm
    exact ⟨ReachControl.trans ⟨_,h.walk⟩ ht,ht'⟩

theorem down (hs : K ⊆ Exchange.box Q i B) (h : ReachControl K p q) :
    ReachControl Q (control B p) (control B q) := by
  obtain ⟨w,hw⟩ := h
  exact ⟨_,project_walk hs hw⟩

theorem fixed (hs : K ⊆ Exchange.box Q i B) (hc : SameComponent Q r (control B p))
    (h : SameComponent K p q) (he : control B p = control B q)
    (hi : ¬ BothSigns (Slot.inside Q r) i) : p = q := by
  obtain ⟨u,hu⟩ := h.1
  obtain ⟨v,hv⟩ := h.2
  have h₁ := project_walk hs hu
  have h₂ := project_walk hs hv
  rw [← he] at h₁ h₂
  obtain ⟨f,hf,hg⟩ := sign_choice hi
  have h₁' := hg.closed (Slot.inside_walk h₁ hc hc)
  have h₂' := hg.closed (Slot.inside_walk h₂ hc hc)
  have ht := height (hu.mono hs)
  have ht' := height (hv.mono hs)
  apply Store.ext he
  rcases hf with rfl|rfl <;>
    simp [Ordinary.cost,projection,pairing,Eliminate.unit,ite_mul] at h₁' h₂' <;> omega

theorem small (hs : K ⊆ Exchange.box Q i B) (hz : Slot K J)
    (hc : SameComponent Q r (control B J.start.pc))
    (hi : ¬ BothSigns (Slot.inside Q r) i) : J.graph.length ≤ Q.length := by
  have hinj {p q} (hp : J.instanceOf.control p) (hq : J.instanceOf.control q)
      (he : control B p = control B q) : p = q := by
    have hu : SameComponent Q r (control B p) :=
      hc.trans ⟨down hs (hz.travel (.inl rfl) hp),down hs (hz.travel hp (.inl rfl))⟩
    exact fixed hs hu ⟨hz.travel hp hq,hz.travel hq hp⟩ he hi
  have hn : (J.graph.map (Store.project B)).Nodup := by
    apply hz.nodup.map_on
    intro a ha b hb he
    have hu : a.src = b.src := hinj (Or.inr (Or.inr ⟨_,ha,Or.inl rfl⟩))
      (Or.inr (Or.inr ⟨_,hb,Or.inl rfl⟩)) (congrArg Arc.src he)
    have hv : a.dst = b.dst := hinj (Or.inr (Or.inr ⟨_,ha,Or.inr rfl⟩))
      (Or.inr (Or.inr ⟨_,hb,Or.inr rfl⟩)) (congrArg Arc.dst he)
    have hw := congrArg Arc.change he
    change a.change = b.change at hw
    cases a;cases b;simp_all only
  have hg : J.graph.map (Store.project B) ⊆ Q := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    exact (edge_facts (hs (hz.sub ha))).1
  simpa using clamp_length hn hg

end Private
end VASS.Ordinary.Raw.Terminal.Outer
