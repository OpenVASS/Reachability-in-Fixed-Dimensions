import Statements.Linear

/-!
Small solutions for a nonnegative integral system. A bound on signed
dependencies on column subsets is converted to a nonnegative bound.
The size of the right side enters only linearly.
-/

namespace VASS.Linear

variable {I J : Type} [Fintype I]

def RelationBound (A : J → I → ℤ) (δ : ℕ) : Prop :=
  ∀ x : I → ℕ, Kernel A x → (∃ i, 0 < x i) →
    ∃ z : I → ℤ, (∀ j, ∑ i, A j i * z i = 0) ∧ (∀ i, x i = 0 → z i = 0) ∧
      (∀ i, (z i).natAbs ≤ δ) ∧ ∃ i, z i ≠ 0

def RayBound (A : J → I → ℤ) (δ : ℕ) : Prop :=
  ∀ x : I → ℕ, Kernel A x → (∃ i, 0 < x i) →
    ∃ v : I → ℕ, Kernel A v ∧ (∀ i, x i = 0 → v i = 0) ∧
      Bounded δ v ∧ ∃ i, 0 < v i

/-- Slack coordinates represent the positive and negative parts of
the right side. Each new column is a signed unit column. -/
def withUnits [DecidableEq J] (A : J → I → ℤ) : J → (I ⊕ J ⊕ J) → ℤ :=
  fun j => Sum.elim (A j) (Sum.elim (fun r => if r = j then -1 else 0)
    (fun r => if r = j then 1 else 0))

def AffineBaseBound : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] (δ : ℕ) (A : J → I → ℤ)
    (x : I → ℕ), RelationBound (withUnits A) δ →
    ∃ r : I → ℕ, (∀ i, r i ≤ x i) ∧ (∀ j, read (A j) r = read (A j) x) ∧
      Bounded ((∑ j, (read (A j) x).natAbs) *
        ((Fintype.card I + 2 * Fintype.card J) * δ)) r

end VASS.Linear
