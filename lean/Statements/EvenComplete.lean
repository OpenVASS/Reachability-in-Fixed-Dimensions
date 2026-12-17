import Statements.EvenMachine

/-!
Completeness for ordinary VASS reachability in even dimension.
The decision problem is a language of all binary words, with
noncanonical words rejected. Membership and the source languages
of the reductions use exactly the same single-tape time class.
-/

namespace VASS.Ordinary

namespace EvenMachine

/-- A single binary tape machine and a single elementary padding
coefficient suffice when the dimension is part of the input. -/
def UniformTape : Prop :=
  ∃ (q c : ℕ) (M : TapeMachine q),
    (∀ (d : ℕ) (A : Instance d), 6 ≤ d → d % 2 = 0 → ∃ b : Bool,
      M.answers (pack A) (cutoff (d/2) c (pack A).length) b ∧
      (Reachable A ↔ b = true)) ∧
    (∀ w, ¬ inDomain w → M.answers w (cutoff 3 c w.length) false)

/-- For a fixed dimension even encodings of a different dimension
are rejected. The transition allowance uses only elementary padding. -/
def FixedTape : Prop :=
  ∀ d : ℕ, 6 ≤ d → d % 2 = 0 →
    ∃ (q c : ℕ) (M : TapeMachine q), ∀ w, ∃ b : Bool,
      M.answers w (cutoff (d/2) c w.length) b ∧ (language d w ↔ b = true)

end EvenMachine

/-- At k = d/2 the decision time is F k with predecessor-class
padding, and the many-one reductions run in predecessor time.
Both halves concern the very same binary language. -/
def EvenComplete : Prop :=
  ∀ d : ℕ, 6 ≤ d → d % 2 = 0 →
    TapeTime (d/2) (EvenMachine.language d) ∧
    ManyOneHard (d/2) (EvenMachine.language d)

end VASS.Ordinary
