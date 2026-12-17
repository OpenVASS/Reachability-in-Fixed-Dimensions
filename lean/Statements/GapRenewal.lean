import Statements.FloorRenewal

/-! HR §§3.1–3.2. After the common floor case the choice is
needed only at positive distance from the projected space, with
stock and travel bounded relative to that distance. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Outer Outer.RankSelection Retain

namespace Plain

def GapAt (r c f g w : ℕ) :=
  ∀ {d L a b P : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (Z : Reservation d) (T : Finset (Fin d)) (x : Stock d)
    (cs : List (Visit d P)) (R : ℕ → ℕ),
    Scene G A H L →
    let V := silentSpace H A.waiting
    SmallKernel V L → CriticalRank r (rankOn H A.waiting) V T →
    P ≤ L → a ≤ b → Visits G A a (b+1) cs → PoolsAt G A cs → Subcones Z.cone cs →
    cs.length ≤ L+1 → Ledger.Paid T x (moves cs) → Z.Ready G A V T x a b (moves cs) L →
    let β := gap V T x
    0 < β → Roof T x (moves cs) (selectionCost w 3 1 L * β) →
    travel T (moves cs) ≤ selectionCost w 3 1 L * β → Monotone R →
    Z.Choice G A V T x a b (moves cs) c (r-1)
      (fun B => selectionCost f 3 1 (L+B)) R (elementary g (d+P+Z.width)) 1

def GapRenewal : Prop :=
  ∀ s, ∃ g, ∀ e w u, ∃ f c₀, ∀ r c, 3 ≤ r → c₀ ≤ c →
    Joint e c (r-1) → LongAt After r c u s → GapAt r c f g w

end Plain

end VASS.Ordinary.Raw.Terminal.Redemption

namespace VASS.Ordinary

def EvenFromGap : Prop :=
  Raw.Terminal.Redemption.Plain.GapRenewal →
    EvenBound ∧ SearchBound evenCase floorIndex

end VASS.Ordinary
