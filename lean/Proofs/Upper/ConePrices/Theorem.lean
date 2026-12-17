import Proofs.Upper.ConePrices.Signed
import Proofs.Upper.RealDual.Separate

namespace VASS.Linear

open Matrix

variable {I J : Type} [Fintype I] [Fintype J] {A : J → I → ℤ} {B M : ℕ}
    {x y z : I → ℝ} {w : I ⊕ I → ℝ} {v : I → ℕ} {s : I → ℤ} {t : ℝ}

theorem cone_prices : ConePrices := by
  intro I J _ _ A M x hm ha B
  let C : Matrix I J ℝ := Matrix.of fun i j => (A j i : ℝ)
  have he (a : J → ℝ) : ∑ j, a j • (fun i => (A j i : ℝ)) = C *ᵥ a := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,C,of_apply]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  simp only [he]
  rw [Program.separation]
  constructor
  · intro h s hs
    apply h (fun i => (s i : ℝ))
    intro j
    have hu : 0 ≤ (dot s (A j) : ℝ) := by exact_mod_cast hs.2 j
    simpa [dot,C,vecMul,dotProduct] using hu
  intro h y hy
  apply Farkas.full_test hm ha h
  intro j
  have hj : 0 ≤ y ⬝ᵥ (fun i => (A j i : ℝ)) := hy j
  rw [dotProduct_comm] at hj
  exact hj

end VASS.Linear
