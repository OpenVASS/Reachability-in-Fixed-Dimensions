import Statements.PendingSuccess

/-! RR §§2 and 5. The last complete section supplies donors for
the first retention. Their credit is zero. Each visit receives
its returned movement and the old surplus payment together. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer Outer.RankSelection

variable {d P : ℕ}

def Donors (ds : List (Visit d P)) (bs : List (Sponsor d P)) :=
  bs.map Sponsor.visit = ds ∧ ∀ b ∈ bs, b.cap = 0

def DonorClose : Prop :=
  ∀ {d P a b c j k L h : ℕ} (G : List (Arc d)) (A : Chunk d) (Z : Reservation d)
    (V : Space d) (T : Finset (Fin d)) (x : Stock d)
    (cs us ds : List (Visit d P)) (F : Visit d P) (bs : List (Sponsor d P))
    (r : List (Stock d)) (δ : ℝ),
    Visits G A F.first (b+1) (F::ds) → AllRaised G A h F.last →
    (∀ E ∈ cs, ∃ Y ∈ F::ds, Y.letter = E.letter) →
    Donors (F::ds) bs → Changes T cs us r →
    Ledger.Paid T x (moves (cs++F::ds)) →
    1 ≤ L → P+visitCap d P P ≤ L → 0 ≤ δ → δ ≤ 1 →
    PendingPlan G A Z V T bs δ x a F.first (moves us) c j k L h →
    Z.Plan G A V T x a b (moves (cs++F::ds)) c j (k+(F::ds).length) L h

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
