import Statements.SpanCatalogue
import Proofs.Upper.Catalogue.Cube
import Proofs.Upper.Components.Inside

/-! A simple cycle of a subgraph stays inside one component.
Only the component cap enters the catalogue of actual effects. -/

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping

variable {d L : ℕ} {F : Journey d} {G w : List (Arc d)} {C : Finset (Stock d)}

theorem LocalBound.cycle_length (h : LocalBound F L) (hg : G ⊆ F.graph)
    (hw : SimpleCycle G w) : w.length ≤ L := by
  obtain ⟨p,hp⟩ := hw.1
  let x : Config d := ⟨p,fun _ => 0⟩
  have hc : SimpleCycle (Slot.atPoint G x).graph w :=
    ⟨⟨p,Slot.inside_walk hp (.self G p) (.self G p)⟩,hw.2⟩
  exact hc.length_le.trans (h.2 _ hg _ (Slot.atPoint_slot G x))

theorem LocalBound.small_effects (h : LocalBound F L) (hg : G ⊆ F.graph) :
    SmallEffects (Journey.effects G) (L*L) := by
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨p,hp⟩ := hw.1
  exact ⟨effect w,fun i => (effect_bound (hp.subset.trans hg) i L
    (fun a ha => h.1 a ha i)).trans (Nat.mul_le_mul_right _ (h.cycle_length hg hw)),rfl⟩

theorem SpanLabel.exists_label (hl : Journey.effects G ⊆ C) : ∃ b, SpanLabel C G b := by
  classical
  obtain ⟨B,hB,hspan,hli⟩ := exists_linearIndependent ℝ (Journey.effects G)
  have hsub : B ⊆ C := hB.trans hl
  letI : Fintype B := (C.finite_toSet.subset hsub).fintype
  have hd : dimension (Submodule.span ℝ B) = B.toFinset.card :=
    finrank_span_set_eq_card (s := B) (show LinearIndepOn ℝ id B from hli)
  rw [hspan] at hd
  refine ⟨B.toFinset,fun _ hx => hsub (Set.mem_toFinset.mp hx),?_,hd.symm,?_,?_⟩
  · rw [Set.coe_toFinset]
    exact hB
  · rw [Set.coe_toFinset]
    exact hli
  · rw [Set.coe_toFinset]
    exact hspan

theorem span_catalogue (d L : ℕ) : ∃ C S, SpanCatalogue d L C S := by
  classical
  obtain ⟨C,hC,hcover⟩ := Journey.catalogue_cube d (L*L)
  let S := fun r => (C.powersetCard r).image fun b : Finset (Stock d) =>
    Submodule.span ℝ (b : Set (Stock d))
  refine ⟨C,S,hC,fun r => Finset.card_image_le.trans (by rw [Finset.card_powersetCard]),?_⟩
  intro F h G hg
  have hs := h.small_effects hg
  have hl := hcover _ hs
  obtain ⟨b,hb⟩ := SpanLabel.exists_label hl
  exact ⟨hl,hs.span,⟨b,hb⟩,Finset.mem_image.mpr
    ⟨b,Finset.mem_powersetCard.mpr ⟨hb.listed,hb.card⟩,hb.spans⟩⟩

end VASS.Ordinary.Raw.Terminal
