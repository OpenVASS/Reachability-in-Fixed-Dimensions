import Statements.Cones
import Mathlib.Algebra.Order.Field.Rat

/-! Bit bounds for the terminal system. All constraints are in
nonnegative standard form. A strict output can be named by a new
coordinate together with the equation defining that coordinate. -/

namespace VASS.Linear

def RationalKernel {I J : Type} [Fintype I] (A : J → I → ℤ) (x : I → ℚ) : Prop :=
  ∀ j, ∑ i, (A j i : ℚ) * x i = 0

/-- The exterior equations retain their designated right side.
The bit-length allowance R occurs once in the exponent. -/
def BaseEstimate : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] (A : J → I → ℤ)
    (R B : ℕ) (x : I → ℕ),
    Fintype.card I + 2*Fintype.card J ≤ 2^B →
    RelationBound (withUnits A) (2^B) → SmallReadings (2^(R+B)) A x →
    ∃ u : I → ℕ, (∀ i, u i ≤ x i) ∧ (∀ j, read (A j) u = read (A j) x) ∧
      (∑ i, u i) ≤ 2^(R+5*B)

/-- A rational feasible homogeneous system has a small integral
direction preserving every strict coordinate and every zero. -/
def DirectionEstimate : Prop :=
  ∀ {I J : Type} [Fintype I] (A : J → I → ℤ) (B : ℕ) (x : I → ℚ),
    Fintype.card I ≤ 2^B → RelationBound A (2^B) →
    RationalKernel A x → (∀ i, 0 ≤ x i) →
    ∃ v, Kernel A v ∧ (∀ i, 0 < v i ↔ 0 < x i) ∧ (∑ i, v i) ≤ 2^(3*B)

end VASS.Linear
