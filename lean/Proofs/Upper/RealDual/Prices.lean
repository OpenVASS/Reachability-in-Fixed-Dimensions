import Proofs.Upper.RealDual.Recession

namespace VASS.Linear.Program

open Matrix

variable {I J : Type} [Fintype I] [Fintype J] {A : Matrix I J ℝ} {b y z : I → ℝ}
    {c x w : J → ℝ} {s : Finset J} {R : Finset (I → ℝ)} {r t u : ℝ} {i : I} {j : J}

theorem prices (hx : Feasible A b x) (hl : ∀ v, Feasible A b v → r ≤ c ⬝ᵥ v) :
    ∃ y, Prices A c y ∧ r ≤ y ⬝ᵥ b := by
  let U : Matrix (J ⊕ Unit) I ℝ :=
    Matrix.of (Sum.elim (fun j i => -A i j) (fun _ => b))
  let v : J ⊕ Unit → ℝ := Sum.elim (-c) (fun _ => r)
  have h : ∀ z, Prices U 0 z → z ⬝ᵥ v ≤ 0 := by
    intro z hz
    let w (j : J) := z (.inl j)
    let t := z (.inr ())
    have h₁ : 0 ≤ w := fun j => hz.1 (.inl j)
    have h₂ : 0 ≤ t := hz.1 (.inr ())
    have h₃ : t • b ≤ A *ᵥ w := by
      intro i
      have hu : (z ᵥ* U) i ≤ 0 := hz.2 i
      simp only [vecMul,dotProduct,Fintype.sum_sum_type,U,of_apply,Sum.elim_inl,Sum.elim_inr,
        mul_neg,Finset.sum_neg_distrib,Fintype.sum_unique] at hu
      change t*b i ≤ (A i) ⬝ᵥ w
      rw [dotProduct_comm]
      rw [neg_add_eq_sub,sub_nonpos] at hu
      exact hu
    have hh := scaled hx hl h₁ h₂ h₃
    rw [dotProduct_comm] at hh
    simp only [dotProduct,Fintype.sum_sum_type,v,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,
      mul_neg,Finset.sum_neg_distrib,Fintype.sum_unique]
    rw [neg_add_eq_sub,sub_nonpos]
    exact hh
  obtain ⟨y,hy,he⟩ := (alternative U v).mpr h
  refine ⟨y,⟨hy,fun j => ?_⟩,?_⟩
  · have hu : -c j ≤ (fun i => -A i j) ⬝ᵥ y := he (.inl j)
    rw [dotProduct_comm] at hu
    simpa only [dotProduct,mul_neg,Finset.sum_neg_distrib,neg_le_neg_iff] using hu
  rw [dotProduct_comm]
  exact he (.inr ())

end VASS.Linear.Program
