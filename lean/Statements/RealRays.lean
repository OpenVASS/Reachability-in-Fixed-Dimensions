import Statements.Conic
import Statements.StrictSystem

/-! Homogeneous real assignments as nonnegative combinations of small
integral ones. This is the quantitative reduction for WA §6.2. -/

namespace VASS.Linear

variable {I J : Type} [Fintype I] [Fintype J] {A : J → I → ℤ} {B M : ℕ}
    {x y : I → ℝ} {v : I → ℕ} {s : Finset I} {i : I} {r : ℝ}

def RealKernel (A : J → I → ℤ) (x : I → ℝ) :=
  (∀ i, 0 ≤ x i) ∧ ∀ j, evaluate (A j) x = 0

def NaturalRay (A : J → I → ℤ) (B : ℕ) (x : I → ℝ) :=
  ∃ v : I → ℕ, Kernel A v ∧ Bounded B v ∧ (∃ i, 0 < v i) ∧ (fun i => (v i : ℝ)) = x

def RealRays : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (A : J → I → ℤ) (x : I → ℝ) (M : ℕ),
    Fits M A →
    let B := box (Fintype.card I) (Fintype.card J) M
    RealKernel A x ↔ Conic (NaturalRay A B) x

end VASS.Linear
