import Proofs.Upper.RealDual.Solve

namespace VASS.Linear.Program

open Matrix

variable {I J : Type} [Fintype I] [Fintype J] {A : Matrix I J ℝ} {b y z : I → ℝ}
    {c x w : J → ℝ} {s : Finset J} {R : Finset (I → ℝ)} {r t u : ℝ} {i : I} {j : J}

theorem separation : Separation := by
  intro I J _ _ A b
  constructor
  · rintro ⟨x,hx,rfl⟩ y hy
    rw [dotProduct_mulVec]
    exact dotProduct_nonneg_of_nonneg hy hx
  intro h
  let U : Matrix (I ⊕ I) J ℝ := Matrix.of (Sum.elim (fun i => A i) (fun i => -A i))
  let z : I ⊕ I → ℝ := Sum.elim b (-b)
  have ht : ∀ w, Prices U 0 w → w ⬝ᵥ z ≤ 0 := by
    intro w hw
    let v (i : I) := w (.inr i) - w (.inl i)
    have hy : 0 ≤ v ᵥ* A := by
      intro j
      have hu : (w ᵥ* U) j ≤ 0 := hw.2 j
      simp only [vecMul,dotProduct,Fintype.sum_sum_type,U,of_apply,Sum.elim_inl,Sum.elim_inr,
        Pi.neg_apply,mul_neg,Finset.sum_neg_distrib] at hu
      change 0 ≤ (v ᵥ* A) j
      simp only [vecMul,dotProduct,v,sub_mul,Finset.sum_sub_distrib]
      linarith only [hu]
    have hv := h v hy
    simp only [dotProduct,v,sub_mul,Finset.sum_sub_distrib] at hv
    simp only [dotProduct,Fintype.sum_sum_type,z,Sum.elim_inl,Sum.elim_inr,
      Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
    linarith only [hv]
  obtain ⟨x,hx,he⟩ := (alternative U z).mpr ht
  refine ⟨x,hx,funext fun i => le_antisymm ?_ (he (.inl i))⟩
  have hh : -b i ≤ (-A i) ⬝ᵥ x := he (.inr i)
  rw [neg_dotProduct,neg_le_neg_iff] at hh
  exact hh

end VASS.Linear.Program
