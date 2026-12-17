import Statements.LocalInheritance

/-! HR (8). Once the entering data of the stored interval
are fixed, a quiet word can use that data for the outer test
count. The count stays independent of its number of visits. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer
open Outer.Alphabet Outer.RankSelection

variable {d : ℕ}

def QuietAt (r c f g w : ℕ) :=
  ∀ {d D L a b P : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (Z : Reservation d) (T : Finset (Fin d)) (x : Stock d)
    (cs : List (Visit d P)) (α : ℝ) (R : ℕ → ℕ),
    Scene G A H L → Entry G A H Z P D L a b →
    let V := silentSpace H A.waiting
    rankOn H A.waiting + rankOn V T ≤ 2*r →
    a ≤ b → Visits G A a (b+1) cs → PoolsAt G A cs → Subcones Z.cone cs →
    cs.length ≤ L+1 → Ledger.Paid T x (moves cs) → Z.Ready G A V T x a b (moves cs) L →
    0 ≤ α → Ledger.Floor T x (moves cs) α → travel T (moves cs) ≤ selectionCost w 3 1 L * α →
    Monotone R → Z.Choice G A V T x a b (moves cs) c (r-1)
      (fun h => selectionCost f 3 1 (L+h)) R (selectionCost g 3 1 D) 1

def QuietStep : Prop :=
  ∀ s, ∃ g, ∀ e w u, ∃ f c₀, ∀ r c, 3 ≤ r → c₀ ≤ c → Joint e c (r-1) →
    LongAt After r c u s → QuietAt r c f g w

def FromQuiet : Prop := QuietStep → WordStep

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

namespace VASS.Ordinary

def EvenFromLocalQuiet : Prop := Raw.Terminal.Redemption.Plain.HR.QuietStep →
  EvenBound ∧ SearchBound evenCase floorIndex

end VASS.Ordinary
