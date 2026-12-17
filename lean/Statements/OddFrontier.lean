import Statements.EvenSlot
import Statements.PairedSteps

/-! An accepting traversal needs only its own supporting subgraph.
The two rank tests use the largest permitted caps from the available
odd-cap and even top-slot estimates. -/

namespace VASS.Ordinary.OddFrontier

def odd (d : ℕ) (_ : Instance d) := 7 ≤ d ∧ d % 2 = 1

def all (d : ℕ) (_ : Instance d) := 6 ≤ d

def rankParameter (d : ℕ) := (floorIndex d + 2) / 2

def componentThreshold (d : ℕ) :=
  if 9 ≤ d then 2 * rankParameter d + 1 else floorIndex d + 1

def rankTest (d : ℕ) (A : Instance d) :=
  lowerRanks d A ∨ 9 ≤ d ∧
    (ComponentCap A.graph (2 * rankParameter d + 1) ∨ TopSlot A (2 * rankParameter d + 2))

def hasRankedRun {d : ℕ} (A : Instance d) :=
  ∃ G : List (Arc d), G.Sublist A.graph ∧
    rankTest d { A with graph := G } ∧ Reachable { A with graph := G }

def usedGraph {d : ℕ} (A : Instance d) (w : List (Arc d)) : List (Arc d) :=
  A.graph.filter fun a => decide (a ∈ w)

def supported (d : ℕ) (A : Instance d) := odd d A ∧ (Reachable A → hasRankedRun A)

def remaining (d : ℕ) (A : Instance d) := odd d A ∧ ¬ hasRankedRun A

end VASS.Ordinary.OddFrontier
