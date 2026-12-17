import Statements.DatedSchedule

/-! The precision absorbs the encoded length term. The resulting
travel coefficient involves only the dimension, the original
update bound and the price coefficient. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Travel Linear Linear.Ordered Linear.Ledger Retain
open Travel.Pricing

def denominator (L C : ℕ) := 8 * C * overhead L

def wordFactor (d C : ℕ) := 4 * (C * (2*d+1) + 1)

def variationFactor (d D C : ℕ) := d * D * wordFactor d C

def SampledTravel : Prop :=
  ∀ {d n P D L C : ℕ} {K : Type} [Fintype K] {S : Positions d n P}
    {T O : Finset (Fin d)} {x : Stock d} {s : ℝ}
    (W : Schedule S D L O T x s (pricePower C (denominator L C)) K)
    (U : Finset (Fin d)) (a : ℕ → ℝ) (z : Stock d) (M F : ℝ),
    U ⊆ T → T ⊆ O → PricePlan (d+1) (d+1) d (Fintype.card (Tests d P)) L C →
    BoundUpdates S.graph D → Sample U x (List.ofFn W.moves) a M F → FixedOff U n W.rate a z →
    let q := discount W.moves a
    travel Finset.univ q ≤ variationFactor d D C * (M + F + s + travel (O \ U) [q.sum])

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
