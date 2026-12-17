import Statements.Central
import Statements.Gordan

/-! A sparse gain with polynomial length and a polynomial obstruction
when gain fails. Neither size depends on the number of available
displacements. -/

namespace VASS.Linear

variable {α : Type} {d : ℕ}

def positiveSum (f : α → Fin d → ℤ) (U : Finset (Fin d)) (l : List α) :=
  ∀ i ∈ U, 0 < (l.map fun a => f a i).sum

def gainCount (d M : ℕ) := d * minorSize d (M+1)

def SparseList : Prop :=
  ∀ {α : Type} [DecidableEq α] {d : ℕ} (f : α → Fin d → ℤ)
    (U : Finset (Fin d)) (l : List α) (M : ℕ),
    positiveSum f U l → (∀ a ∈ l, ∀ i ∈ U, (f a i).natAbs ≤ M) →
    ∃ u : List α, u ⊆ l ∧ positiveSum f U u ∧ u.toFinset.card ≤ U.card ∧
      u.length ≤ gainCount U.card M

def PolynomialAlternative : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (A : J → I → ℤ) (M : ℕ),
    Fits M A →
    let d := Fintype.card I
    (∃ x, Gains A x ∧ (Finset.univ.filter fun j => 0 < x j).card ≤ d ∧
      (∑ j, x j) ≤ gainCount d M) ∨
    (∃ y, Obstructs A y ∧ Bounded (minorSize d M) y)

end VASS.Linear
