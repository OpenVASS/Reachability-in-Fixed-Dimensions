import Statements.MixedDescent
import Statements.Search

/-! The full six-counter conclusion and its immediate consequence
in width five. Both search bounds include the cutoff calculation. -/

namespace VASS.Ordinary

def SixChain : Prop :=
  ∃ c, ∀ {d L : ℕ} (s : Raw.Chain d), d = 6 → s.Problem L → s.Closed (cutoff 3 c L)

def sixCase (d : ℕ) (_ : Instance d) := d = 6

def SixUpper : Prop :=
  WitnessBound sixCase floorIndex ∧ SearchBound sixCase floorIndex

def fiveOrSix (d : ℕ) (_ : Instance d) := 5 ≤ d ∧ d ≤ 6

def ThroughSix : Prop :=
  WitnessBound fiveOrSix ceilingIndex ∧ SearchBound fiveOrSix ceilingIndex

end VASS.Ordinary
