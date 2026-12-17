import Statements.PieceChoices

/-! HR §§3.2–3.3. Internal residuals keep their original letters.
The whole prefix can be changed again using the outside pool.
At the successful height each residual is executed on a matching
visit of the suffix. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer
open Outer.Alphabet Outer.RankSelection

variable {d : ℕ}

def InternalReturn : Prop :=
  ∀ {d P a b l c j k L h : ℕ} (G : List (Arc d)) (A : Chunk d)
    (Z : Reservation d) (V : Space d) (T : Finset (Fin d)) (x : Stock d)
    (cs us ds : List (Visit d P)) (F : Visit d P) (p : List (Stock d)),
    l ≤ F.first → Visits G A F.first (b+1) (F::ds) → AllRaised G A h F.last →
    (∀ E ∈ cs, ∃ Y ∈ F::ds, Y.letter = E.letter) →
    Changes T cs us p → Ledger.Paid T x (moves (cs++F::ds)) →
    1 ≤ L → P+visitCap d P P ≤ L → Z.Plan G A V T x a l (moves us) c j k L h →
    Z.Plan G A V T x a b (moves (cs++F::ds)) c j (k+(F::ds).length) L h

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
