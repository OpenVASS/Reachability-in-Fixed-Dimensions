import Statements.VisitPreparation
import Statements.ForcedLows

/-! Use FL on the plan after the changes to individual visits.
The first cut reads the opening stock and the final cut reads
the stock after the last movement. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer
open Outer.Alphabet Outer.RankSelection

variable {d : ℕ}

noncomputable def levelAt (R : Finset (Fin d)) (x : Stock d) (p : List (Stock d)) (i : ℕ) :=
  mass R (x + (p.take i).sum)

def Raises (R : Finset (Fin d)) (x : Stock d) (q : List (Stock d))
    (s : ℝ) (K i j : ℕ) :=
  ∀ t, i ≤ t → t ≤ j → s ≤ K * levelAt R x q t

def CanRaise {P : ℕ} (G : List (Arc d)) (A : Chunk d) (I : Letter d P)
    (T R : Finset (Fin d)) (x : Stock d) (a b : ℕ) (p : List (Stock d))
    (s : ℝ) (K i j : ℕ) :=
  ∃ q, Improves G A I T T x a b p q ∧ Raises R x q s K i j

def LiftAt (c : ℕ) :=
  ∀ {d P D a b m : ℕ} (G : List (Arc d)) (A : Chunk d) (V : Space d)
    (I : Letter d P) (T R : Finset (Fin d)) (x : Stock d) (p : List (Stock d))
    (s : ℝ) (u v : Fin m → ℕ),
    Market G A V I D a b → AtCuts G A a b p → Ledger.Paid T x p →
    R ⊆ T → rankOn V R = rankOn V T → 0 < s →
    (∀ i, u i ≤ v i ∧ v i ≤ p.length) →
    (∀ i j, i < j → ∃ t, v i < t ∧ t < u j ∧ s ≤ levelAt R x p t) →
    let K := selectionCost c 3 1 (D+1)
    K < m → ∃ i, CanRaise G A I T R x a b p s K (u i) (v i)

def CutLifts : Prop := FL.ForcedLows → ∃ c, 1 ≤ c ∧ LiftAt c

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
