import Statements.EvenWords
import Statements.Upper

/-! Select all even dimensions from six or one prescribed such
dimension. If a word has no selected parse its clock defaults to
level three. The selectors and the reply have elementary programs. -/

namespace VASS.Ordinary.EvenMachine

open Numerical
open scoped Classical

def eligible (d : ℕ) := 6 ≤ d ∧ d % 2 = 0

def Selects (p : ℕ → Prop) : Prop :=
  (∀ d, p d → eligible d) ∧
  ∀ {X : Type} (V : (X → ℕ) → Prop) (d : X → ℕ),
    (∃ t, Eval 3 V d t) → Test V (fun x => p (d x))

def selected (p : ℕ → Prop) (w : Word) := ∃ d, p d ∧ language d w

noncomputable def clockIndex (p : ℕ → Prop) (w : Word) :=
  3 + sum (fun i => if p i ∧ valid i w then i/2 - 3 else 0) (w.length+1)

def accepts (p : ℕ → Prop) (w : Word) (N : ℕ) :=
  ∃ d < w.length+1, p d ∧ bounded d N w

noncomputable def reply (p : ℕ → Prop) (w : Word) (N : ℕ) : Bool :=
  if accepts p w N then true else false

def PolicyTests : Prop :=
  ∀ p, Selects p → ∀ {X : Type} (V : (X → ℕ) → Prop) (N : X → ℕ) (w : X → Word),
    (∃ t, Eval 3 V N t) →
    (∃ t, Eval 3 V (fun x => (w x).length) t) →
    (∃ t, Eval 3 V (fun x => encode (w x)) t) →
    (∃ t, Eval 3 V (fun x => clockIndex p (w x)) t) ∧
    (∃ t, Eval 3 V (fun x => encode [reply p (w x) (N x)]) t)

def PolicyCorrect : Prop :=
  ∃ c, ∀ p, Selects p → ∀ w,
    selected p w ↔ reply p w (cutoff (clockIndex p w) c w.length) = true

end VASS.Ordinary.EvenMachine
