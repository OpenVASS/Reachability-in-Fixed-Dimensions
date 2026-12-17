import Statements.IntervalPrices
import Statements.Optimization

/-! The remaining case of HR §3.2 has positive distance
at most the credit. Its count cannot use the number of visits. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer
open Outer.Alphabet Outer.RankSelection

variable {d : ℕ}

def CreditAt (g w v : ℕ) :=
  ∀ {d D L a b P : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (Z : Reservation d) (T : Finset (Fin d)) (x : Stock d) (cs : List (Visit d P)),
    Scene G A H L → Entry G A H Z P D L a b →
    let V := silentSpace H A.waiting
    2 ≤ rankOn V T →
    a ≤ b → Visits G A a (b+1) cs → PoolsAt G A cs → Subcones Z.cone cs →
    cs.length ≤ L+1 → Ledger.Paid T x (moves cs) → Z.Ready G A V T x a b (moves cs) L →
    let β := gap V T x
    0 < β → β ≤ Z.credit → Roof T x (moves cs) (selectionCost w 3 1 L * β) →
    travel T (moves cs) ≤ selectionCost w 3 1 L * β →
    Optimized G A Z V T x cs a b (selectionCost g 3 1 D) (selectionCost v 3 1 L)

def CreditOptimization : Prop := ∃ g, ∀ w, ∃ v, CreditAt g w v

def FreeOptimization : Prop :=
  IntervalPrices → CreditOptimization → Optimization

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
