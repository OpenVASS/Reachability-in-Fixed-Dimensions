import Proofs.Upper.RealDual.Prices
import Proofs.Upper.RealDual.Separate

namespace VASS.Linear.Program

open Matrix

variable {I J : Type} [Fintype I] [Fintype J] {A : Matrix I J ℝ} {b y z : I → ℝ}
    {c x w : J → ℝ} {s : Finset J} {R : Finset (I → ℝ)} {r t u : ℝ} {i : I} {j : J}

theorem gap (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ) (x : J → ℝ) (y : I → ℝ) :
    (c - y ᵥ* A) ⬝ᵥ x + y ⬝ᵥ (A *ᵥ x - b) = c ⬝ᵥ x - y ⬝ᵥ b := by
  rw [sub_dotProduct,dotProduct_sub,dotProduct_mulVec]
  exact sub_add_sub_cancel ..

theorem real_dual : RealDual := by
  intro I J _ _ A b c r hx hl
  obtain ⟨w,hw⟩ := hx
  obtain ⟨y,hy,hr⟩ := prices hw hl
  refine ⟨y,hy,hr,fun x h => ⟨gap ..,?_⟩⟩
  have hu : 0 ≤ A *ᵥ x - b := fun i => sub_nonneg.mpr (h.2 i)
  have hv : 0 ≤ c - y ᵥ* A := fun j => sub_nonneg.mpr (hy.2 j)
  have he := (gap A b c x y).le.trans (sub_le_sub_left hr _)
  constructor
  · intro i
    have h' := (le_add_of_nonneg_left (dotProduct_nonneg_of_nonneg hv h.1)).trans he
    apply le_trans _ h'
    exact Finset.single_le_sum (f := fun j => y j * (A *ᵥ x - b) j)
      (fun j _ => mul_nonneg (hy.1 j) (hu j)) (Finset.mem_univ i)
  intro j
  have h' := (le_add_of_nonneg_right (dotProduct_nonneg_of_nonneg hy.1 hu)).trans he
  apply le_trans _ h'
  exact Finset.single_le_sum (f := fun i => (c - y ᵥ* A) i * x i)
    (fun i _ => mul_nonneg (hv i) (h.1 i)) (Finset.mem_univ j)

end VASS.Linear.Program
