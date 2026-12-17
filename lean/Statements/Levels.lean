import Statements.Linear

/-! An affine level at control p is represented by a system
A x = A r(p) / q(p), with rational representative r(p)/q(p).
The same matrix is used for all controls, in either scan direction. -/

namespace VASS.Linear

variable {I J P : Type} [Fintype I]

def OnLevel (A : J → I → ℤ) (r : I → ℤ) (q : ℕ) (x : I → ℕ) : Prop :=
  ∀ j, (q : ℤ)*read (A j) x = ∑ i, A j i * r i

def levelSize (d X : ℕ) := d*(X*X) + X + 1

def threshold (d m X : ℕ) := box d (m+d) (levelSize d X)

/-- A small coordinate common to all the indicated levels, or a single
nonnegative integral direction, vanishing on W and positive on D.
The threshold does not depend on any activation height or prefix length. -/
def LevelAlternative : Prop :=
  ∀ {I J P : Type} [Fintype I] [Fintype J] (X : ℕ) (A : J → I → ℤ)
    (r : P → I → ℤ) (q : P → ℕ) (W D : Set I),
    Fits X A → (∀ p i, (r p i).natAbs ≤ X) → (∀ p, 0 < q p) →
    let B := threshold (Fintype.card I) (Fintype.card J) X
    (∃ i ∈ D, ∀ p x, OnLevel A (r p) (q p) x → (∀ j ∈ W, x j ≤ X) → x i ≤ B) ∨
    ∃ v, Kernel A v ∧ (∀ j ∈ W, v j = 0) ∧ (∀ i ∈ D, 0 < v i) ∧
      Bounded (Fintype.card I * B) v

end VASS.Linear
