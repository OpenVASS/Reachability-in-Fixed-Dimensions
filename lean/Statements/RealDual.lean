import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.Real.Basic

/-! The finite real programs used in the return price argument.
The right sides and multiplicities in WA B.2 may be real. -/

namespace VASS.Linear.Program

open Matrix

variable {I J : Type} [Fintype I] [Fintype J] {A : Matrix I J ℝ} {b y z : I → ℝ}
    {c x w : J → ℝ} {s : Finset J} {R : Finset (I → ℝ)} {r t u : ℝ} {i : I} {j : J}

def Feasible (A : Matrix I J ℝ) (b : I → ℝ) (x : J → ℝ) :=
  0 ≤ x ∧ b ≤ A *ᵥ x

def Prices (A : Matrix I J ℝ) (c : J → ℝ) (y : I → ℝ) :=
  0 ≤ y ∧ y ᵥ* A ≤ c

def Alternative : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (A : Matrix I J ℝ) (b : I → ℝ),
    (∃ x, Feasible A b x) ↔ ∀ y, Prices A 0 y → y ⬝ᵥ b ≤ 0

def Separation : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (A : Matrix I J ℝ) (b : I → ℝ),
    (∃ x, 0 ≤ x ∧ A *ᵥ x = b) ↔ ∀ y, 0 ≤ y ᵥ* A → 0 ≤ y ⬝ᵥ b

/-- Every lower bound on a feasible minimization problem has a dual
certificate. At a feasible point the gap controls every slack term. -/
def RealDual : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (A : Matrix I J ℝ) (b : I → ℝ)
    (c : J → ℝ) (r : ℝ), (∃ x, Feasible A b x) →
    (∀ x, Feasible A b x → r ≤ c ⬝ᵥ x) →
    ∃ y, Prices A c y ∧ r ≤ y ⬝ᵥ b ∧ ∀ x, Feasible A b x →
      (c - y ᵥ* A) ⬝ᵥ x + y ⬝ᵥ (A *ᵥ x - b) = c ⬝ᵥ x - y ⬝ᵥ b ∧
      (∀ i, y i * ((A *ᵥ x) i - b i) ≤ c ⬝ᵥ x - r) ∧
      (∀ j, (c j - (y ᵥ* A) j)*x j ≤ c ⬝ᵥ x - r)

end VASS.Linear.Program
