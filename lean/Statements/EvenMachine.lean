import Statements.EvenEncoding
import Statements.Transducer
import Statements.Upper

/-! Deterministic multitape time on the canonical binary input.
Each machine must halt and output a single bit on every input.
The uniform machine also rejects words outside its domain. -/

namespace VASS.Ordinary.EvenMachine

def inDomain (w : Word) : Prop :=
  ∃ (d : ℕ) (A : Instance d), 6 ≤ d ∧ d % 2 = 0 ∧ pack A = w

def UniformMachine : Prop :=
  ∃ (q r c : ℕ) (M : Transducer q r),
    (∀ (d : ℕ) (A : Instance d), 6 ≤ d → d % 2 = 0 → ∃ b : Bool,
      M.prints (pack A) [b] (cutoff (d/2) c (pack A).length) ∧
      (Reachable A ↔ b = true)) ∧
    (∀ w, ¬ inDomain w → M.prints w [false] (cutoff 3 c w.length))

def FixedMachine : Prop :=
  ∀ d : ℕ, 6 ≤ d → d % 2 = 0 →
    ∃ (q r c : ℕ) (M : Transducer q r), ∀ w, ∃ b : Bool,
      M.prints w [b] (cutoff (d/2) c w.length) ∧ (language d w ↔ b = true)

end VASS.Ordinary.EvenMachine
