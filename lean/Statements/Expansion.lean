import Statements.Minors

/-! Appending a small set of rows and columns to a large system.
The bit estimate uses the number of new indices as a multiplier. -/

namespace VASS.Linear

variable {I J : Type}

/-- The old block uses precisely the rows outside R and columns outside C. -/
def BlockBound (A : J → I → ℤ) (R : Finset J) (C : Finset I) (δ : ℕ) :=
  ∀ (n : ℕ) (r : Fin n → J) (c : Fin n → I),
    (∀ i, r i ∉ R) → (∀ i, c i ∉ C) → (square A r c).det.natAbs ≤ δ

def Expansion : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (A : J → I → ℤ)
    (R : Finset J) (C : Finset I) (m M δ : ℕ),
    1 ≤ m → Fintype.card J ≤ m → Fintype.card I ≤ m → 1 ≤ M →
    BlockBound A R C δ →
    (∀ j i, j ∈ R ∨ i ∈ C → (A j i).natAbs ≤ M) →
    MinorBound A ((m*M)^(R.card+C.card)*δ)

def BitExpansion : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (A : J → I → ℤ)
    (R : Finset J) (C : Finset I) (B k : ℕ),
    Fintype.card J ≤ 2^B → Fintype.card I ≤ 2^B → R.card + C.card ≤ k →
    BlockBound A R C (2^B) →
    (∀ j i, j ∈ R ∨ i ∈ C → (A j i).natAbs ≤ 2^B) →
    MinorBound A (2^((2*k+1)*B))

/-- An integral direction through a given positive coordinate can use
at most one more variable than the number of equations. -/
def SparseHit : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (A : J → I → ℤ)
    (δ : ℕ) (x : I → ℕ) (i : I), MinorBound A δ → Kernel A x → 0 < x i →
    ∃ v, Kernel A v ∧ 0 < v i ∧ (∀ j, x j = 0 → v j = 0) ∧ Bounded δ v ∧
      (Finset.univ.filter fun j => 0 < v j).card ≤ Fintype.card J + 1

end VASS.Linear
