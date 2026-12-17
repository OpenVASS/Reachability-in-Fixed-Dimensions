import Statements.Catalogue
import Proofs.Upper.GroupProduct.Lemma
import Proofs.Upper.Box.Weights

namespace VASS.Ordinary.Journey
open Linear Linear.Ordered Linear.Grouping Linear.Ordered.Family

variable {d L V A : ℕ} {G : List (Arc d)}

theorem bounded_effects (hl : G.length ≤ L)
    (hv : ∀ a ∈ G, ∀ i, (a.change i).natAbs ≤ V) :
    SmallEffects (effects G) (L*V) := by
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨p,hp⟩ := hw.1
  exact ⟨effect w,fun i => (effect_bound hp.subset i V (fun a ha => hv a ha i)).trans
    (Nat.mul_le_mul_right _ (hw.length_le.trans hl)),rfl⟩

theorem catalogue_cube (d A : ℕ) :
    ∃ C : Finset (Stock d), C.card ≤ (2*A+1)^d ∧
      ∀ Z : Set (Stock d), SmallEffects Z A → Z ⊆ C := by
  classical
  let row (a : Fin d → Fin (2*A+1)) : Row d := fun i => ((a i).val : ℤ) - A
  refine ⟨Finset.univ.image fun a => liftRow (row a),?_,?_⟩
  · exact Finset.card_image_le.trans (by
      rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin])
  · intro Z h v hv
    obtain ⟨b,hb,rfl⟩ := h _ hv
    let a : Fin d → Fin (2*A+1) := fun i => ⟨(b i + A).toNat,by have := hb i;omega⟩
    refine Finset.mem_image.mpr ⟨a,Finset.mem_univ _,congrArg liftRow ?_⟩
    funext i
    simp only [row,a]
    have := hb i;omega

theorem small_joint {I : Type} {g : I → List (Arc d)}
    (hl : ∀ i, (g i).length ≤ L) (hv : ∀ i, ∀ a ∈ g i, ∀ j, (a.change j).natAbs ≤ V) :
    SmallSpace (Submodule.span ℝ (⋃ i, effects (g i))) (L*V) := by
  apply SmallEffects.span
  intro v hv'
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hv'
  exact bounded_effects (hl i) (hv i) v hi

end VASS.Ordinary.Journey
