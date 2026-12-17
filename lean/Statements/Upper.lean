import Statements.Ordinary
import Statements.Hierarchy

/-!
Uniform witness claims of "Half the dimension for every even number
of counters". The elementary padding constant is independent of both
dimension and instance. The unrestricted odd case uses a ceiling.
-/

namespace VASS.Ordinary

/-- An elementary enlargement. Fixed iterates of F₂ with an additive
constant suffice to dominate any fixed elementary padding. -/
def elementary (c n : ℕ) := (F 2)^[c] (n+c)

def cutoff (k c s : ℕ) := F k (elementary c s)

def WitnessBound (P : ∀ d, Instance d → Prop) (level : ℕ → ℕ) : Prop :=
  ∃ c, ∀ (d : ℕ) (A : Instance d), P d A → Reachable A →
    Short A (cutoff (level d) c A.size)

def evenCase (d : ℕ) (_ : Instance d) := 6 ≤ d ∧ d % 2 = 0

def oddComponent (d : ℕ) (A : Instance d) :=
  7 ≤ d ∧ d % 2 = 1 ∧ A.stronglyConnected

def allCases (d : ℕ) (_ : Instance d) := 5 ≤ d

def floorIndex (d : ℕ) := d / 2

def ceilingIndex (d : ℕ) := (d+1) / 2

def EvenBound := WitnessBound evenCase floorIndex

def OddComponentBound := WitnessBound oddComponent floorIndex

def CeilingBound := WitnessBound allCases ceilingIndex

end VASS.Ordinary
