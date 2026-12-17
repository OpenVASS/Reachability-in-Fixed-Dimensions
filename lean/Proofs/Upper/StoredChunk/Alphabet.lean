import Statements.StoredChunk
import Proofs.Upper.ExactStores.Map
import Proofs.Upper.OuterLetters.Alphabet

/-! Weak signs are sufficient but not necessary. It suffices that
the stored cycle vectors cannot cancel at a common control. Then the
projection of every restricted product is injective on each component,
so that the original visit alphabet bound still applies. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W F J D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}
variable {I : Finset (Fin d)} {i : Fin d} {M' a b T P : ℕ}
  {Y : Site d} {t : List (Site d)} {β : Stock d} {m₀ : List (Stock d)}
variable {C : Chunk d} {Q : List (Arc d)}

namespace NoOpposite

theorem of_signs
    (h : ∀ p, ∀ i ∈ D, (∀ w, Walk G p w p → 0 ≤ effect w i) ∨
      (∀ w, Walk G p w p → effect w i ≤ 0)) : NoOpposite G D := by
  intro p u v hu hv hr i hi
  have he := hr i hi
  rw [effect_append] at he
  rcases h p i hi with h|h
  · have := h u hu
    have := h v hv
    omega
  have := h u hu
  have := h v hv
  omega

theorem equal_readings {fs : List (Row d)} (hs : K ⊆ MultiStore.graph G B fs)
    (hw : Walk K p w q) (he : MultiStore.control B fs p = MultiStore.control B fs q)
    (hz : ∀ a ∈ fs, cost a w = 0) : p = q := by
  induction fs generalizing K p q w with
  | nil => exact he
  | cons a fs ih =>
    rw [MultiStore.graph] at hs
    have hc := ih (List.Subset.refl _) (Store.project_walk hs hw) he
      (fun f hf => by rw [cost,Store.projection]; exact hz f (List.mem_cons_of_mem _ hf))
    have hv := Store.store_cost hs hw
    rw [hz _ List.mem_cons_self,add_zero] at hv
    exact Store.ext hc hv.symm

theorem injective (h : NoOpposite G D) (hs : K ⊆ MultiStore.graph G B (units D))
    (hc : SameComponent K p q)
    (he : MultiStore.control B (units D) p = MultiStore.control B (units D) q) : p = q := by
  obtain ⟨u,hu⟩ := hc.1
  obtain ⟨v,hv⟩ := hc.2
  have h₁ := MultiStore.down_walk hs hu
  have h₂ := MultiStore.down_walk hs hv
  rw [he] at h₁ h₂
  have hz := restores_units hs (hu.append hv)
  have hm := h _ _ _ h₁ h₂ (by
    intro i hi
    rw [effect_append,MultiStore.effect_project,MultiStore.effect_project,← effect_append]
    exact hz i hi)
  apply equal_readings hs hu he
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have := hm i (Finset.mem_toList.mp hi)
  rw [MultiStore.effect_project] at this
  rwa [cost,Eliminate.pair_unit]

theorem slot_size {Z : Journey d} (h : NoOpposite G D)
    (hs : K ⊆ MultiStore.graph G B (units D)) (hz : Slot K Z) (ha : Outer.Alphabet G P) :
    Z.graph.length ≤ P := by
  let f := MultiStore.control B (units D)
  let g := MultiStore.project B (units D)
  let S : Set ℕ := {p | Z.instanceOf.control p}
  have hi : Set.InjOn f S := by
    intro i h₁ j h₂
    exact h.injective (hz.sub.trans hs)
      ⟨Instance.traffic hz.strong h₁ h₂,Instance.traffic hz.strong h₂ h₁⟩
  have hn : (Z.graph.map g).Nodup := by
    apply hz.nodup.map_on
    intro a ha b hb he
    have hu : a.src = b.src := hi (Or.inr (Or.inr ⟨_,ha,Or.inl rfl⟩))
      (Or.inr (Or.inr ⟨_,hb,Or.inl rfl⟩)) (congrArg Arc.src he)
    have hv : a.dst = b.dst := hi (Or.inr (Or.inr ⟨_,ha,Or.inr rfl⟩))
      (Or.inr (Or.inr ⟨_,hb,Or.inr rfl⟩)) (congrArg Arc.dst he)
    have hw := congrArg Arc.change he
    change a.change = b.change at hw
    cases a;cases b;simp_all only
  let X := Slot.atPoint G ⟨f Z.start.pc,0⟩
  have hr {i j} (hi : Z.instanceOf.control i) (hj : Z.instanceOf.control j) :
      ReachControl G (f i) (f j) := by
    obtain ⟨w,hw⟩ := hz.travel hi hj
    exact ⟨_,MultiStore.down_walk hs hw⟩
  have hc {i} (hi : Z.instanceOf.control i) : SameComponent G (f Z.start.pc) (f i) :=
    ⟨hr (.inl rfl) hi,hr hi (.inl rfl)⟩
  have hh : Z.graph.map g ⊆ X.graph := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    exact Slot.inside_mem.mpr ⟨MultiStore.edge (hs (hz.sub ha)),
      hc (Or.inr (Or.inr ⟨_,ha,Or.inl rfl⟩)),hc (Or.inr (Or.inr ⟨_,ha,Or.inr rfl⟩))⟩
  have hl := (ha.2 G (List.Subset.refl _) X (Slot.atPoint_slot ..)).1
  exact (List.length_map ..).ge.trans ((clamp_length hn hh).trans hl)

theorem alphabet (h : NoOpposite G D) (hs : K ⊆ MultiStore.graph G B (units D))
    (ha : Outer.Alphabet G P) : Outer.Alphabet K P := by
  apply Outer.alphabet_of_size
  · exact fun a he => ha.1 (MultiStore.project B (units D) a) (MultiStore.edge (hs he))
  intro Q hq Z hz
  exact h.slot_size (hq.trans hs) hz ha

end NoOpposite
end VASS.Ordinary.Raw.Terminal
