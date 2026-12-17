import Statements.GuardedVisits
import Statements.LetterMeet

/-! HR (8). The remaining quiet words have a common stock floor
and a bound for travel in units of this floor. Their receiving
cones already include all the letters of the word. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Outer Outer.RankSelection Retain

namespace Reservation

def QuietAt (r c f g w : ℕ) :=
  ∀ {d L a b P : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (Z : Reservation d) (T : Finset (Fin d)) (x : Stock d)
    (cs : List (Visit d P)) (α : ℝ) (R : ℕ → ℕ),
    Scene G A H L →
    let V := silentSpace H A.waiting
    SmallKernel V L → rankOn H A.waiting + rankOn V T ≤ 2*r →
    P ≤ L → a ≤ b → Visits G A a (b+1) cs → PoolsAt G A cs → Subcones Z.cone cs →
    cs.length ≤ L+1 → Ledger.Paid T x (moves cs) → Z.Ready G A V T x a b (moves cs) L →
    0 ≤ α → Ledger.Floor T x (moves cs) α →
    Ledger.travel T (moves cs) ≤ (selectionCost w 3 1 L : ℝ)*α → Monotone R →
    Z.Choice G A V T x a b (moves cs) c (r-1)
      (fun B => selectionCost f 3 1 (L+B)) R (elementary g (d+P+Z.width)) 1

def QuietStep : Prop :=
  ∃ g, ∀ e w, ∃ f c₀, ∀ r c, 3 ≤ r → c₀ ≤ c → Inherited e c (r-1) → QuietAt r c f g w

def FromQuiet : Prop := QuietStep → WordStep

end Reservation

end VASS.Ordinary.Raw.Terminal.Redemption

namespace VASS.Ordinary

def EvenFromQuiet : Prop :=
  Raw.Terminal.Redemption.Reservation.QuietStep → EvenBound ∧ SearchBound evenCase floorIndex

end VASS.Ordinary
