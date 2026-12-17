import Statements.Terminal
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
Determinantal estimates for the joint exterior equations. Empty
minors have determinant one. Repeating a row or a column is harmless
since the determinant is then zero.
-/

namespace VASS.Linear

variable {I J : Type} {n : ℕ}

def square (A : J → I → ℤ) (r : Fin n → J) (c : Fin n → I) :
    Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i k => A (r i) (c k)

def MinorBound (A : J → I → ℤ) (δ : ℕ) :=
  ∀ (n : ℕ) (r : Fin n → J) (c : Fin n → I), (square A r c).det.natAbs ≤ δ

def DeterminantalRelations : Prop :=
  ∀ {I J : Type} [Fintype I] (A : J → I → ℤ) (δ : ℕ),
    MinorBound A δ → RelationBound A δ

def UnitMinors : Prop :=
  ∀ {I J : Type} [DecidableEq J] (A : J → I → ℤ) (δ : ℕ),
    MinorBound A δ → MinorBound (withUnits A) δ

def BaseMinorEstimate : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (A : J → I → ℤ)
    (R B : ℕ) (x : I → ℕ),
    Fintype.card I + 2*Fintype.card J ≤ 2^B →
    MinorBound A (2^B) → SmallReadings (2^(R+B)) A x →
    ∃ u : I → ℕ, (∀ i, u i ≤ x i) ∧ (∀ j, read (A j) u = read (A j) x) ∧
      (∑ i, u i) ≤ 2^(R+5*B)

def DirectionMinorEstimate : Prop :=
  ∀ {I J : Type} [Fintype I] (A : J → I → ℤ) (B : ℕ) (x : I → ℚ),
    Fintype.card I ≤ 2^B → MinorBound A (2^B) →
    RationalKernel A x → (∀ i, 0 ≤ x i) →
    ∃ v, Kernel A v ∧ (∀ i, 0 < v i ↔ 0 < x i) ∧ (∑ i, v i) ≤ 2^(3*B)

end VASS.Linear
