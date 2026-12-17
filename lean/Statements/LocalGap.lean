import Statements.LocalQuiet

/-! HR §§3.1–3.2 under the weaker count needed by inherited
selection. The test count may use D and is independent of the
number of visits and the reciprocal of the spending limit. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer
open Outer.Alphabet Outer.RankSelection

variable {d : ℕ}

def GapAt (r c f g w : ℕ) :=
  ∀ {d D L a b P : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (Z : Reservation d) (T : Finset (Fin d)) (x : Stock d)
    (cs : List (Visit d P)) (R : ℕ → ℕ),
    Scene G A H L → Entry G A H Z P D L a b →
    let V := silentSpace H A.waiting
    CriticalRank r (rankOn H A.waiting) V T →
    a ≤ b → Visits G A a (b+1) cs → PoolsAt G A cs → Subcones Z.cone cs →
    cs.length ≤ L+1 → Ledger.Paid T x (moves cs) → Z.Ready G A V T x a b (moves cs) L →
    let β := gap V T x
    0 < β → Roof T x (moves cs) (selectionCost w 3 1 L * β) →
    travel T (moves cs) ≤ selectionCost w 3 1 L * β → Monotone R →
    Z.Choice G A V T x a b (moves cs) c (r-1)
      (fun h => selectionCost f 3 1 (L+h)) R (selectionCost g 3 1 D) 1

def GapStep : Prop :=
  ∀ s, ∃ g, ∀ e w u, ∃ f c₀, ∀ r c, 3 ≤ r → c₀ ≤ c → Joint e c (r-1) →
    LongAt After r c u s → GapAt r c f g w

def FromGap : Prop := GapStep → QuietStep

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

namespace VASS.Ordinary

def EvenFromLocalGap : Prop := Raw.Terminal.Redemption.Plain.HR.GapStep →
  EvenBound ∧ SearchBound evenCase floorIndex

end VASS.Ordinary
