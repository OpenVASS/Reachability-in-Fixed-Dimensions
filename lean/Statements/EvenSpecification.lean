import Statements.EvenComplete

/-! Comparison with the size convention of the reachability
theorem, and the exact range of the hardness reduction. -/

namespace VASS.Ordinary

namespace EvenMachine

/-- One constant before the dimension bounds both witness length
and tape transitions, measured using the original instance size. -/
def UniformBounds : Prop :=
  ∃ (q c : ℕ) (M : TapeMachine q),
    ∀ (d : ℕ) (A : Instance d), 6 ≤ d → d % 2 = 0 →
      let t := cutoff (d/2) c A.size
      (Reachable A ↔ Short A t) ∧
      ∃ b : Bool, M.answers (pack A) t b ∧ (Reachable A ↔ b = true)

/-- Restrictions on the image of the reduction only. -/
def unitInstance {d : ℕ} (A : Instance d) : Prop :=
  (∀ i, A.source.stock i = 0 ∧ A.target.stock i = 0) ∧
  ∀ a ∈ A.graph, ∃ i, (a.change i).natAbs = 1 ∧ ∀ j, j ≠ i → a.change j = 0

/-- On *every* source word the reduction writes an actual instance
of the right dimension. It cannot signal rejection by a parse error. -/
def CanonicalReductions : Prop :=
  ∀ d : ℕ, 6 ≤ d → d % 2 = 0 →
    ∀ L : Word → Prop, TapeTime (d/2) L →
      ∃ (A : Word → Instance d) (q r c : ℕ) (T : Transducer q r), ∀ w,
        let t := pad (d/2) c w.length
        T.prints w (pack (A w)) t ∧ (pack (A w)).length ≤ t ∧
        unitInstance (A w) ∧ (L w ↔ Reachable (A w))

end EvenMachine

/-- The class theorem together with explicit guarantees about
the encoding, running times and range of the reductions. -/
def EvenSpecification : Prop :=
  EvenComplete ∧ EvenMachine.CodeProperties ∧
  EvenMachine.UniformBounds ∧ EvenMachine.UniformTape ∧
  EvenMachine.FixedTape ∧ EvenMachine.CanonicalReductions

end VASS.Ordinary
