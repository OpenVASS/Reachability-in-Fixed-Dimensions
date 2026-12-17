import Statements.Linear

/-!
Strict simultaneous gain in a finite list of rows with nonnegative
integer multiplicities, or a nonzero nonnegative price against it.
The inequalities below have no rational relaxation in the conclusion.
-/

namespace VASS.Linear

variable {I J : Type} [Fintype I] [Fintype J]

/-- Each A j is one allowed displacement. -/
def Gains (A : J → I → ℤ) (x : J → ℕ) := ∀ i, 0 < read (fun j => A j i) x

def Obstructs (A : J → I → ℤ) (y : I → ℕ) :=
  (∃ i, 0 < y i) ∧ ∀ j, read (A j) y ≤ 0

def GainAlternative : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (A : J → I → ℤ),
    (∃ x, Gains A x) ↔ ¬ ∃ y, Obstructs A y

def SmallAlternative : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (M : ℕ) (A : J → I → ℤ),
    1 ≤ M → Fits M A →
    let d := Fintype.card I
    let m := Fintype.card J
    (∃ x, Gains A x ∧ Bounded ((m+d)*box (m+d) d M) x) ∨
    (∃ y, Obstructs A y ∧ Bounded (box (d+m) m M) y)

end VASS.Linear
