import Proofs.Upper.ReadingWidth.Readings

/-! Count lifts of one old edge by the two endpoint names. The names
need be injective only within a component, even when the original
word has a large number of visits. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Chunk d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {β : Stock d}
variable {b a g z M T N : ℕ}

variable {I D : Finset (Fin d)} {f : ℕ → ℕ}
variable {i : Fin d} {ξ η : Stocking d} {u v : List (Arc d)} {a' : Arc d}

namespace Seen

theorem labels (hs : StoredChunk G K f A.after A C) (hr : RigidStore K f A.after)
    (hn : ¬WidePair A B) :
    ∃ g : ℕ → Fin d → Fin (B+1), ∀ p q, (∃ ξ, Seen K C p ξ) → (∃ η, Seen K C q η) →
      SameComponent K p q → f p = f q → g p = g q → p = q := by
  have h : ∀ p, ∃ ξ, (∃ η, Seen K C p η) → Seen K C p ξ := by
    intro p
    by_cases hp : ∃ η, Seen K C p η
    · exact ⟨hp.choose,fun _ => hp.choose_spec⟩
    exact ⟨0,fun h => (hp h).elim⟩
  choose g hg using h
  refine ⟨fun p => label B (g p),?_⟩
  intro p q hp hq hc hf he
  have hx := hg p hp
  have hy := hg q hq
  apply hx.rigid hy hr hf
  by_cases ha : p = q
  · subst q
    exact fun _ _ => rfl
  have hE : ∀ e ∈ K, Travel.relabel f e ∈ A.word := by
    intro e h
    rw [← hs.forget]
    exact List.mem_map_of_mem (hs.supported h)
  obtain ⟨u,hu⟩ := hc.1
  obtain ⟨v,hv⟩ := hc.2
  have h₁ := hu.map f _ hE (fun _ => rfl) (fun _ => rfl)
  have h₂ := hv.map f _ hE (fun _ => rfl) (fun _ => rfl)
  rw [← hf] at h₁ h₂
  have hc' : CancelsAt A (f p) := by
    refine ⟨_,_,h₁,h₂,?_,?_⟩
    · intro i hi
      rw [← List.map_append,effect_relabel]
      exact hs.restore _ _ (hu.append hv) i hi
    exact fun h => ha (hr p q u hu hf fun i hi => by
      have hh := h i hi
      rwa [effect_relabel] at hh)
  have hY := hy.image hs
  rw [← hf] at hY
  exact eq_of_label hc' hn (hx.image hs) hY he

theorem slot_bound {Q : List (Arc d)} (hs : StoredChunk G K f A.after A C)
    (hr : RigidStore K f A.after) (hc : Run K C.start C.word C.finish)
    (hn : ¬WidePair A B) (ha : Alphabet G P) (hq : Q ⊆ K) (hz : Slot Q Z) :
    Z.graph.length ≤ readingBound d P B := by
  obtain ⟨g,hg⟩ := labels hs hr hn
  let t (e : Arc d) := ((Travel.relabel f e,g e.src),g e.dst)
  let X := Slot.atPoint G ⟨f Z.start.pc,0⟩
  let R := (Finset.univ : Finset (Fin d → Fin (B+1))).toList
  have hR : R.length = (B+1)^d := by simp [R]
  have hsub := hz.sub.trans hq
  have hreach {p q} (h₁ : Z.instanceOf.control p) (h₂ : Z.instanceOf.control q) :
      ReachControl K p q := by
    obtain ⟨w,hw⟩ := hz.travel h₁ h₂
    exact ⟨_,hw.mono hq⟩
  have hscc {p q} (h₁ : Z.instanceOf.control p) (h₂ : Z.instanceOf.control q) :
      SameComponent K p q := ⟨hreach h₁ h₂,hreach h₂ h₁⟩
  have head {e} (h : e ∈ Z.graph) : Z.instanceOf.control e.src :=
    .inr (.inr ⟨_,h,.inl rfl⟩)
  have tail {e} (h : e ∈ Z.graph) : Z.instanceOf.control e.dst :=
    .inr (.inr ⟨_,h,.inr rfl⟩)
  have hmem {e} (h : e ∈ Z.graph) := endpoints hc (hs.supported (hsub h))
  have hu : (Z.graph.map t).Nodup := by
    apply hz.nodup.map_on
    intro e he a ha' h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    obtain ⟨h₃,h₄⟩ := Prod.mk.inj h₁
    have hsrc : e.src = a.src := hg _ _ (hmem he).1 (hmem ha').1
      (hscc (head he) (head ha')) (congrArg Arc.src h₃) h₄
    have hdst : e.dst = a.dst := hg _ _ (hmem he).2 (hmem ha').2
      (hscc (tail he) (tail ha')) (congrArg Arc.dst h₃) h₂
    have hchg := congrArg Arc.change h₃
    change e.change = a.change at hchg
    cases e
    cases a
    simp_all only
  have hp {p q} (h : ReachControl K p q) : ReachControl G (f p) (f q) := by
    obtain ⟨w,hw⟩ := h
    exact ⟨_,hw.map f _ hs.edge (fun _ => rfl) (fun _ => rfl)⟩
  have h₀ {p} (h : Z.instanceOf.control p) : SameComponent G (f Z.start.pc) (f p) :=
    ⟨hp (hreach (.inl rfl) h),hp (hreach h (.inl rfl))⟩
  have hT : Z.graph.map t ⊆ (X.graph ×ˢ R) ×ˢ R := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    have hX : Travel.relabel f e ∈ X.graph :=
      Slot.inside_mem.mpr ⟨hs.edge _ (hsub he),h₀ (head he),h₀ (tail he)⟩
    exact List.mem_product.mpr ⟨List.mem_product.mpr ⟨hX,by simp [R]⟩,by simp [R]⟩
  have h := clamp_length hu hT
  rw [List.length_map,List.length_product,List.length_product,hR] at h
  have hX := (ha.2 G (List.Subset.refl _) X (Slot.atPoint_slot ..)).1
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hX))

end Seen
end VASS.Ordinary.Raw.Terminal.Outer
