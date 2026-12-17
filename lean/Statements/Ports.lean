import Statements.Joint

/-! Local linear systems with variable ports. All variables are
nonnegative integers. The original assignment records the right
sides of the equations and the two original port markings. -/

namespace VASS.Ordinary.Raw.Chain

variable {d : ℕ}

structure Model (d : ℕ) where
  X : Type
  R : Type
  finX : Fintype X
  finR : Fintype R
  row : R → X → ℤ
  old : X → ℕ
  left : Fin d → X
  right : Fin d → X

attribute [instance] Model.finX Model.finR

namespace Model

variable (M : Model d)

def input (v : M.X → ℕ) (i : Fin d) := v (M.left i)

def output (v : M.X → ℕ) (i : Fin d) := v (M.right i)

def Same (v : M.X → ℕ) := ∀ j, Linear.read (M.row j) v = Linear.read (M.row j) M.old

def Large (B T t : ℕ) (v : M.X → ℕ) := ∀ i, T ≤ M.old i → t*B ≤ v i

end Model
end VASS.Ordinary.Raw.Chain
