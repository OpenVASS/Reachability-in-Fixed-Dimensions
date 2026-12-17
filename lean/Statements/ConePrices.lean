import Statements.RealRays
import Statements.RealDual
import Statements.Farkas

/-! A finite set of integral tests for residuals in a letter cone.
The bound depends on its integral columns alone. Both the conic
coefficients and the tested residual may be arbitrary reals. -/

namespace VASS.Linear

open Matrix

variable {I J : Type} [Fintype I] [Fintype J] {A : J → I → ℤ} {B M : ℕ}
    {x y z : I → ℝ} {w : I ⊕ I → ℝ} {v : I → ℕ} {s : I → ℤ} {t : ℝ}

def NaturalWeak (A : J → I → ℤ) (B : ℕ) (x : I → ℝ) :=
  ∃ v : I → ℕ, Bounded B v ∧ (∀ j, 0 ≤ read (A j) v) ∧ (fun i => (v i : ℝ)) = x

def ValidPrice (A : J → I → ℤ) (B : ℕ) (s : I → ℤ) :=
  (∀ i, (s i).natAbs ≤ B) ∧ ∀ j, 0 ≤ dot s (A j)

def priceBound (d m M : ℕ) := box (2*d+m) m M

def ConePrices : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (A : J → I → ℤ) (M : ℕ) (x : I → ℝ),
    1 ≤ M → Fits M A →
    let B := priceBound (Fintype.card I) (Fintype.card J) M
    (∃ a : J → ℝ, 0 ≤ a ∧ ∑ j, a j • (fun i => (A j i : ℝ)) = x) ↔
      ∀ s, ValidPrice A B s → 0 ≤ evaluate s x

end VASS.Linear
