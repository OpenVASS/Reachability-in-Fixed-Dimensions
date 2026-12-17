import Statements.EvenFiring

/-! A single elementary expression tests whether the input is
canonical. A second expression tests for a witness of length at
most N. The latter takes N as a numeric input. -/

namespace VASS.Ordinary.EvenMachine

open Numerical

def BinaryTests : Prop :=
  ∀ {X : Type} (V : (X → ℕ) → Prop) (d N : X → ℕ) (w : X → Word),
    (∃ t, Eval 3 V d t) → (∃ t, Eval 3 V N t) →
    (∃ t, Eval 3 V (fun x => (w x).length) t) →
    (∃ t, Eval 3 V (fun x => encode (w x)) t) →
    Test V (fun x => valid (d x) (w x)) ∧
      Test V (fun x => bounded (d x) (N x) (w x))

end VASS.Ordinary.EvenMachine
