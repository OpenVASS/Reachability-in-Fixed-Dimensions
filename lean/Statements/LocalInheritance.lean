import Statements.LocalGraphs
import Statements.DetectingWord

/-! Inherited selection with a cost fixed before the first
peak test. D bounds the original graph of each local offer.
The length L of the full stored scene can be much larger. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer
open Outer.Alphabet Outer.RankSelection

variable {d : ℕ}

structure Entry (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (Z : Reservation d) (P D L a b : ℕ) : Prop where
  dim : d ≤ D
  visits : P ≤ D
  width : Z.width ≤ D+1
  size : D ≤ L
  updates : BoundUpdates G D
  small : SmallKernel (silentSpace H A.waiting) D
  graphs : CutGraphs G A D a (b+1)

def WordAt (r c f g : ℕ) :=
  ∀ {d D L a b P : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (Z : Reservation d) (T : Finset (Fin d)) (x : Stock d)
    (cs : List (Visit d P)) (R : ℕ → ℕ),
    Scene G A H L → Entry G A H Z P D L a b →
    let V := silentSpace H A.waiting
    rankOn H A.waiting + rankOn V T ≤ 2*r →
    a ≤ b → Visits G A a (b+1) cs → PoolsAt G A cs → cs.length ≤ L+1 →
    Ledger.Paid T x (moves cs) → Z.Ready G A V T x a b (moves cs) L → Monotone R →
    Z.Choice G A V T x a b (moves cs) c (r-1)
      (fun h => selectionCost f 3 1 (L+h)) R (selectionCost g 3 1 D) 1

def Inheritance : Prop :=
  ∀ g, ∃ e₀, ∀ e f, ∃ c₀, ∀ r c,
    3 ≤ r → e₀ ≤ e → c₀ ≤ c →
    Reservation.Inherited e c (r-1) → WordAt r c f g → Reservation.Inherited e c r

def WordStep : Prop :=
  ∀ s, ∃ g, ∀ e u, ∃ f c₀, ∀ r c, 3 ≤ r → c₀ ≤ c → Joint e c (r-1) →
    LongAt After r c u s → WordAt r c f g

def FromWord : Prop := WordStep → JointRules

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

namespace VASS.Ordinary

def EvenFromLocalWord : Prop := Raw.Terminal.Redemption.Plain.HR.WordStep →
  EvenBound ∧ SearchBound evenCase floorIndex

end VASS.Ordinary
