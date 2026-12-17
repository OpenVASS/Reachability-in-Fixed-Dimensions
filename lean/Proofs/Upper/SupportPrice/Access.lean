import Proofs.Upper.SupportedMixed.Theorem
import Proofs.Upper.SupportPrice.Drift
import Proofs.Upper.MixedProjection.Extension

/-! A single coordinate determines all stored rows when it realizes
their joint rank. Transfer the visit count and the inactive floors on
the entire product without a connectivity assumption. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Chunk d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {β : Stock d}
variable {b a g z M T N : ℕ}

variable {I D : Finset (Fin d)} {f : ℕ → ℕ}
variable {i : Fin d} {ξ η : Stocking d} {u v : List (Arc d)} {a' : Arc d}

theorem support_access :
    ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (A : Chunk d)
        (i : Fin d) (P s h U E : ℕ),
      d ≤ P → (supportVisit A).graph.length ≤ P → BoundUpdates G P →
      cycleSpace G ≤ H → A.Good G s h U → i ∈ A.after →
      rankOn H A.after ≤ rankOn H {i} → ¬Drift A i E →
      ∃ (K : List (Arc d)) (f : ℕ → ℕ) (C : Chunk d), ∃ js bs,
        K.length ≤ (s+1)*elementary c P ∧ BoundUpdates K P ∧
        ExactMap G K f A.after ∧ C.forget f = A ∧ Run K C.start C.word C.finish ∧
        InactiveRows K C.start (A.waiting \ working (silentSpace H A.after) A.waiting) ∧
        ComponentRoute K C.start C.word C.finish js bs ∧
        js.length ≤ P*(E+1) + elementary c P := by
  obtain ⟨c,hc⟩ := supported_projection
  refine ⟨c,?_⟩
  intro d G H A i P s h U E hd hl hv hg hu hi hr hw
  let X := supportVisit A
  have hX : Support.Supported X :=
    ⟨hu.run.restrict (support_above A),support_below A⟩
  have hs : X.graph ⊆ G := (support_below A).trans hu.run.subset
  have hv' : BoundUpdates X.graph P := fun _ h j => hv _ (hs h) j
  have hb : Limited X.graph X.start X.word i s :=
    fun _ _ _ he hp => hu.small i hi _ _ _ he (hp.mono hs)
  obtain ⟨Z,f,js,bs,hK,hV,he,hI,hroute,hcount⟩ :=
    hc X A.waiting i P s E hd hl hv' hX (support_motion hw) hb
  have hp : cycleSpace X.graph ≤ H := (cycleSpace_mono hs).trans hg
  have hd : ({i} : Finset (Fin d)) ⊆ A.after := Finset.singleton_subset_iff.mpr hi
  have hm := he.toExactMap.extend_rows hp hd hr
  have ht : A.waiting \ working (silentSpace H A.after) A.waiting ⊆
      A.waiting \ working (silentSpace (cycleSpace X.graph) {i}) A.waiting := by
    rw [← silent_extension H hd hr]
    intro j h
    obtain ⟨hw,hn⟩ := Finset.mem_sdiff.mp h
    refine Finset.mem_sdiff.mpr ⟨hw,fun h => hn ?_⟩
    obtain ⟨_,v,hv,hne⟩ := mem_working.mp h
    exact mem_working.mpr ⟨hw,v,⟨hp hv.1,hv.2⟩,hne⟩
  let C : Chunk d := ⟨Z.start,Z.finish,Z.word,A.waiting,A.after⟩
  have hf : C.forget f = A := by
    unfold C Chunk.forget
    simp only [he.first,he.last,he.initial,he.final,he.word]
    rfl
  exact ⟨Z.graph,f,C,js,bs,hK,hV,⟨fun _ h => hs (hm.edge _ h),hm.restore⟩,hf,he.walk,
    ⟨fun _ h => hI.floor _ (ht h),fun _ h => hI.zero _ (ht h)⟩,hroute,hcount⟩

end VASS.Ordinary.Raw.Terminal.Outer
