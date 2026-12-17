import Statements.EvenPaths

/-! Endpoint and firing tests in the elementary instruction
set. All parameters, including the dimension, are inputs. -/

namespace VASS.Ordinary.EvenMachine

open Numerical

def FiringTest : Prop :=
  ∀ {X : Type} (V : (X → ℕ) → Prop) (d m b z y N : X → ℕ),
    (∃ t, Eval 3 V d t) → (∃ t, Eval 3 V m t) → (∃ t, Eval 3 V b t) →
    (∃ t, Eval 3 V z t) → (∃ t, Eval 3 V y t) → (∃ t, Eval 3 V N t) →
    (∀ x, 0 < b x) →
    Test V (fun x => Short (candidate (d x) (m x) (b x) (z x) (y x)) (N x))

end VASS.Ordinary.EvenMachine
