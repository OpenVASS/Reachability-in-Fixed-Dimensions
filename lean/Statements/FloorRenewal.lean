import Statements.RenewalPrice

/-! HR (7) with the travel bound from (8). Each full-rank
projection has a common positive floor. Only the entering mass
and the tested travel need upper bounds at this scale. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer Outer.RankSelection

def FloorAt (r c f g w : ℕ) :=
  ∀ {d L a b P : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (Z : Reservation d) (T : Finset (Fin d)) (x : Stock d)
    (cs : List (Visit d P)) (β : ℝ) (R : ℕ → ℕ),
    Scene G A H L →
    let V := silentSpace H A.waiting
    SmallKernel V L → 2 ≤ rankOn V T → rankOn H A.waiting + rankOn V T ≤ 2*r →
    P ≤ L → a ≤ b → Visits G A a (b+1) cs → PoolsAt G A cs →
    cs.length ≤ L+1 → Paid T x (moves cs) → Z.Ready G A V T x a b (moves cs) L →
    0 < β → RankFloor V T x (moves cs) β →
    mass T x ≤ selectionCost w 3 1 L * β → travel T (moves cs) ≤ selectionCost w 3 1 L * β →
    Monotone R →
    Z.Choice G A V T x a b (moves cs) c (r-1)
      (fun B => selectionCost f 3 1 (L+B)) R (elementary g (d+P+Z.width)) 1

def FloorRenewal : Prop :=
  ∀ s, ∃ g, ∀ e w u, ∃ f, ∀ r c, 3 ≤ r →
    Joint e c (r-1) → LongAt After r c u s → FloorAt r c f g w

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
