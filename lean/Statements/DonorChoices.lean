import Statements.DonorRenewal

/-! Choose the last complete section over the refined letters.
One more bisection either authorizes its donors or stores
the input through the first donor, leaving fewer letters. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer Outer.Alphabet Outer.RankSelection Greedy

noncomputable def donorWidth (d P s N : ℕ) := Fintype.card (Mark d P) + donorTests d P s N

def DonorChoices : Prop :=
  ∀ {d P L J N c r e f s g t a b : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (Z : Reservation d) (T : Finset (Fin d)) (x : Stock d) (B : Thresholds) (U β : ℝ)
    (μ R : ℕ → ℕ) (cs : List (Visit d P)),
    let V := silentSpace H A.waiting
    FirstRules G A H Z T B U β P L J N c r e f s g t μ →
    a ≤ b → Visits G A a (b+1) cs → PoolsAt G A cs → Subcones Z.cone cs →
    cs.length ≤ L+1 → Z.Ready G A V T x a b (moves cs) L → Paid T x (moves cs) →
    RankFloor V T x (moves cs) β →
    mass T x + ((selectionCost t 3 1 L : ℝ)+1)*travel T (moves cs) ≤ U →
    Monotone R →
    Z.Choice G A V T x a b (moves cs) c (r-1) μ R (donorWidth d P s N)
      (donorSites J N L + (L+1))

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
