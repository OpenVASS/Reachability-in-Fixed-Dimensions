import Statements.Hardness
import Statements.EvenEncoding

/-! Arithmetic tests used for recognizing bounded computations.
The numerical instruction set is used here only at its elementary
level, so all calls to the predecessor evaluate F₂. -/

namespace VASS.Ordinary.EvenMachine

open Numerical

def Test {X : Type} (V : (X → ℕ) → Prop) (P : X → Prop) : Prop :=
  ∃ (f work : X → ℕ), Eval 3 V f work ∧ ∀ x, P x ↔ 0 < f x

def ArithmeticTests : Prop :=
  ∀ {X : Type} (V : (X → ℕ) → Prop) (n g t u : X → ℕ),
    Eval 3 V n t → Eval 3 V g u →
    (∃ h, Eval 3 V (fun x => n x / g x) h) ∧
    (∃ h, Eval 3 V (fun x => n x % g x) h) ∧
    (∃ h, Eval 3 V (fun x => (n x).size) h) ∧
    ∀ P : X × ℕ → Prop, Test (index V) P →
      Test V (fun x => ∃ i < n x, P (x,i)) ∧
      Test V (fun x => ∀ i < n x, P (x,i))

end VASS.Ordinary.EvenMachine
