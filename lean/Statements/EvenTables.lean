import Statements.EvenTests

/-! Access to a rectangular array by elementary arithmetic.
The table and every coordinate use strict bounds. -/

namespace VASS.Ordinary.EvenMachine

open Numerical

def digit (b z i : ℕ) := z / b^i % b

def table (b l z i j : ℕ) := digit b (digit (b^l) z i) j

def DigitTables : Prop :=
  (∀ b m l : ℕ, 0 < b → ∀ f : Fin m → Fin l → ℕ, (∀ i j, f i j < b) →
    ∃ z < (b^l)^m, ∀ (i : Fin m) (j : Fin l), table b l z i j = f i j) ∧
  (∀ b l z i j : ℕ, 0 < b → table b l z i j < b) ∧
  (∀ {X : Type} (V : (X → ℕ) → Prop) (b l z i j : X → ℕ),
    (∃ t, Eval 3 V b t) → (∃ t, Eval 3 V l t) → (∃ t, Eval 3 V z t) →
    (∃ t, Eval 3 V i t) → (∃ t, Eval 3 V j t) →
    ∃ t, Eval 3 V (fun x => table (b x) (l x) (z x) (i x) (j x)) t)

end VASS.Ordinary.EvenMachine
