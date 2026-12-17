import Statements.Carrier

/-! An integer grid for logarithmic scheduling. In units of
k², the budget pays four constant losses, the tour drift away
from the interpolation, and the weight of one variable batch.
The number of steps is linear in the bit bound m. -/

namespace VASS.Ordinary.Raw.Dyadic

def grain (k F : ℕ) := 8*F*(k*k)+1

def allowance (P : ℕ) := P*P*((P*P+2)*P)

def depth (k F : ℕ) :=
  let P := grain k F
  2*(4+2*allowance P+P)*(k*k)

def count (P m : ℕ) := 2*((m+1)*P)

def period (P m : ℕ) := 2*(P*2^m)

def drift (D N j r : ℕ) := ((D : ℤ)*j - (r : ℤ)*N).natAbs

def Credit : Prop :=
  ∀ k F m : ℕ,
    let P := grain k F
    let N := count P m
    let D := period P m
    ∃ t : ℕ → ℕ, t 0 = 0 ∧ t N = D ∧
      (∀ j, j < N → t j ≤ t (j+1) ∧ t (j+1) ≤ D) ∧
      ∀ x y, depth k F ≤ min x y → 2^m ≤ F*max x y →
        ∀ j, j < N →
          let r := t j
          let s := t (j+1)
          (D*4 + drift D N j r + (s-r)*2^m)*(k*k) ≤ (D-r)*x + r*y

end VASS.Ordinary.Raw.Dyadic
