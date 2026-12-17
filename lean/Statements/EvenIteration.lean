import Statements.EvenClock
import Statements.Upper

/-! The two arithmetic functions needed by the hierarchy
interpreter and the transition budget including all body calls. -/

namespace VASS.Ordinary.EvenMachine

open Numerical

def IterationTests : Prop :=
  ∀ {X : Type} (V : (X → ℕ) → Prop) (b i n : X → ℕ),
    (∃ t, Eval 3 V b t) → (∃ t, Eval 3 V i t) → (∃ t, Eval 3 V n t) →
    (∃ t, Eval 3 V (fun x => nextArg (b x) (i x) (n x)) t) ∧
    (∃ t, Eval 3 V (fun x => nextStack (b x) (i x) (n x)) t)

def bodyTime (a b M y : ℕ) := elementary a (M+y+b+1)

def loopTime (a k y : ℕ) :=
  ((k+1)*y)*(1+bodyTime a (k+2) (capacity k y) y) + 1

end VASS.Ordinary.EvenMachine
