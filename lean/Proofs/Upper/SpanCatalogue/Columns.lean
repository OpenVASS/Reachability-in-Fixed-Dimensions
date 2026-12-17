import Statements.CatalogueRescan
import Proofs.Upper.Equations.Selection
import Proofs.Upper.Lattice.Space

/-! Keep the columns of the correcting minor itself. Its nonzero
determinant rules out both padding and dependent columns. -/

namespace VASS.Ordinary.Raw.Terminal.Spine

open Linear Linear.Ordered Linear.Grouping

variable {d l r h : ℕ} {B : Spine d l r}
  {a : Fin h → Fin d} {c : Fin h → Fin l × Fin r}

theorem selected_independent (hn : (square B.matrix a c).det ≠ 0) :
    LinearIndependent ℝ (B.selected c) := by
  let M := (Int.castRingHom ℝ).mapMatrix (square B.matrix a c)
  have hm : M.det ≠ 0 := by
    unfold M
    rw [← RingHom.map_det]
    change ((square B.matrix a c).det : ℝ) ≠ 0
    exact_mod_cast hn
  let restrict : Stock d →ₗ[ℝ] Stock h :=
    { toFun := fun x i => x (a i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact LinearIndependent.of_comp restrict (Matrix.linearIndependent_cols_of_det_ne_zero hm)

theorem selected_span (he : columnSpace (columns B.matrix c) = columnSpace B.matrix) :
    Submodule.span ℝ (Set.range (B.selected c)) = B.space := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨c i,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply (change_field (fun j k => B.matrix k (c j)) (fun k => B.matrix k i)).mpr
    change InSpace (columns B.matrix c) (fun k => B.matrix k i)
    unfold InSpace
    rw [he]
    exact InSpace.column i

theorem selected_nonempty (hn : (square B.matrix a c).det ≠ 0) (i : Fin h) :
    B.cycle (c i).1 (c i).2 ≠ [] := by
  intro e
  apply hn
  apply Matrix.det_eq_zero_of_column_eq_zero i
  intro j
  change effect (B.cycle (c i).1 (c i).2) (a j) = 0
  rw [e]
  rfl

end VASS.Ordinary.Raw.Terminal.Spine
