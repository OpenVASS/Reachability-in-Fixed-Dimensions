import Statements.ScheduledRenewal

/-! Prepare the input to the marked recursion from the original
visits and a list of qualifying donors. The changes retained
for the final payments include merging offers at a common cut. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer Outer.Alphabet Outer.RankSelection

def InitialRegionAt (e : ℕ) :=
  ∀ {d P L n a b J C W : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (Z : Reservation d) (T : Finset (Fin d)) (x : Stock d) (B : Thresholds)
    (cs : List (Visit d P)) (funds : List (Sponsor d P)) (U β : ℝ),
    let V := silentSpace H A.waiting
    Scene G A H L → P ≤ L → 2 ≤ rankOn V T → Visits G A a b cs → PoolsAt G A cs →
    Subcones Z.cone cs → cs.length ≤ n → n*(2*W+1) ≤ J →
    Z.Ready G A V T x a (b-1) (moves cs) J → Paid T x (moves cs) →
    B.Valid d C W U β → RankFloor V T x (moves cs) β →
    mass T x + (selectionCost e 3 1 L : ℝ) * travel T (moves cs) ≤ U →
    (∀ F ∈ cs, ∃ Y ∈ funds, Qualifies V x F Y.visit) →
    ∃ ds t w, Changes T cs ds t ∧ moves (trail w) = moves ds ∧
      Region G A V Z T x B U n J Finset.univ funds a b x w

def InitialRegion : Prop := ∃ e, InitialRegionAt e

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
