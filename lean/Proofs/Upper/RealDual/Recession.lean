import Proofs.Upper.RealDual.Solve

namespace VASS.Linear.Program

open Matrix

variable {I J : Type} [Fintype J] {A : Matrix I J ℝ} {b y z : I → ℝ}
    {c x w : J → ℝ} {s : Finset J} {R : Finset (I → ℝ)} {r t u : ℝ} {i : I} {j : J}

theorem recession (hx : Feasible A b x) (hl : ∀ v, Feasible A b v → r ≤ c ⬝ᵥ v)
    (hw : 0 ≤ w) (ha : 0 ≤ A *ᵥ w) : 0 ≤ c ⬝ᵥ w := by
  by_contra! h
  let k := (c ⬝ᵥ x - r + 1) / -(c ⬝ᵥ w)
  have hk : 0 ≤ k := div_nonneg (by linarith [hl x hx]) (neg_nonneg.mpr h.le)
  have hf : Feasible A b (x+k • w) := by
    refine ⟨fun j => add_nonneg (hx.1 j) (mul_nonneg hk (hw j)),?_⟩
    rw [mulVec_add,mulVec_smul]
    exact fun i => (hx.2 i).trans (le_add_of_nonneg_right (mul_nonneg hk (ha i)))
  have hs := hl _ hf
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul] at hs
  have he : k * -(c ⬝ᵥ w) = c ⬝ᵥ x - r + 1 :=
    div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr h))
  linarith only [he,hs]

theorem scaled (hx : Feasible A b x) (hl : ∀ v, Feasible A b v → r ≤ c ⬝ᵥ v)
    (hw : 0 ≤ w) (ht : 0 ≤ t) (ha : t • b ≤ A *ᵥ w) : t*r ≤ c ⬝ᵥ w := by
  rcases ht.eq_or_lt with rfl|hp
  · rw [zero_smul] at ha
    rw [zero_mul]
    exact recession hx hl hw ha
  have hf : Feasible A b (t⁻¹ • w) := by
    refine ⟨fun j => mul_nonneg (inv_nonneg.mpr hp.le) (hw j),?_⟩
    rw [mulVec_smul]
    intro i
    exact (le_inv_mul_iff₀ hp).mpr (ha i)
  have he := hl _ hf
  rw [dotProduct_smul,smul_eq_mul,le_inv_mul_iff₀ hp] at he
  exact he

end VASS.Linear.Program
