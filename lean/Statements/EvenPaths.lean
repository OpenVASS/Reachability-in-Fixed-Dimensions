import Statements.EvenCandidates

/-! A bounded certificate consists of a length and the
codes of the configurations at all cuts. For each adjacent
pair some arc must fire. Every entry is a natural number. -/

namespace VASS.Ordinary.EvenMachine

variable {d : ℕ}

def follows (G : List (Arc d)) (r : ℕ → Config d) (l : ℕ) :=
  ∀ i < l, ∃ a ∈ G, a.Fires (r i) (r (i+1))

def certifies (A : Instance d) (r : ℕ → Config d) (l : ℕ) :=
  r 0 = A.source ∧ r l = A.target ∧ follows A.graph r l

def bounded (d N : ℕ) (w : Word) :=
  ∃ A : Instance d, pack A = w ∧ Short A N

def TablePaths : Prop :=
  ∀ d m b z y N : ℕ, 0 < b →
    let A := candidate d m b z y
    let B := (N+1)*b
    Short A N ↔
      ∃ l < N+1, ∃ c < tableLimit d l B, certifies A (row d B c) l

def BoundedTest : Prop :=
  ∀ d N (w : Word),
    let b := 2^w.length
    bounded d N w ↔
      ∃ m < w.length+1, ∃ z < tableLimit d m b, ∃ y < tableLimit d m b,
      let A := candidate d m b z y
      pack A = w ∧ Short A N

end VASS.Ordinary.EvenMachine
