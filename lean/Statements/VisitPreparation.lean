import Statements.FreeOptimization

/-! HR §3.2 and LR §3. Optimize once per visit and keep the
internal returns separate. The total variation on any low
interval uses the number of visits and the local constant. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer
open Outer.Alphabet Outer.RankSelection

variable {d : ℕ}

def Prepared (G : List (Arc d)) (A : Chunk d) (V : Space d)
    {P B : ℕ} (I : Letter d B) (T : Finset (Fin d)) (x : Stock d)
    (cs : List (Visit d P)) (a b : ℕ) (s : ℝ) (K : ℕ) :=
  ∃ ds p, Changes T cs ds p ∧ Improves G A I T T x a b (moves cs) (moves ds) ∧
    Economical V T x (moves ds) s (cs.length*K)

def PrepareAt (c : ℕ) :=
  ∀ {d B P D a b : ℕ} (G : List (Arc d)) (A : Chunk d) (V : Space d)
    (I : Letter d B) (T : Finset (Fin d)) (x : Stock d) (cs : List (Visit d P)) (s : ℝ),
    Market G A V I D a b → Run G A.start A.word A.finish → P ≤ D →
    Visits G A a b cs → Subcones I cs → Ledger.Paid T x (moves cs) → 0 < s →
    Prepared G A V I T x cs a b s (selectionCost c 3 1 D)

def VisitPreparation : Prop := IntervalPrices → ∃ c, PrepareAt c

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
