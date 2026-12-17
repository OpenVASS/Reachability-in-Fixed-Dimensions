import Statements.Linear

/-!
Rational cone membership with integer witnesses on both sides.
A multiplier t > 0 clears the common denominator. The coefficients
of a separating row can have either sign.
-/

namespace VASS.Linear

variable {I J : Type} [Fintype I] [Fintype J]

def dot (f b : I → ℤ) := ∑ i, f i * b i

def Represents (A : J → I → ℤ) (b : I → ℤ) (x : J → ℕ) (t : ℕ) :=
  0 < t ∧ ∀ i, read (fun j => A j i) x = (t : ℤ)*b i

def Separates (A : J → I → ℤ) (b f : I → ℤ) :=
  0 < dot f b ∧ ∀ j, dot f (A j) ≤ 0

def FarkasAlternative : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (A : J → I → ℤ) (b : I → ℤ),
    (∃ x t, Represents A b x t) ↔ ¬ ∃ f, Separates A b f

def FarkasBound : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (M : ℕ) (A : J → I → ℤ) (b : I → ℤ),
    1 ≤ M → Fits M A → (∀ i, (b i).natAbs ≤ M) →
    let d := Fintype.card I
    let m := Fintype.card J
    let B := box (m+1) d M
    let C := box (2*d+(m+1)) (m+1) M
    (∃ x t, Represents A b x t ∧ Bounded B x ∧ t ≤ B) ∨
    (∃ f, Separates A b f ∧ ∀ i, (f i).natAbs ≤ C)

end VASS.Linear
