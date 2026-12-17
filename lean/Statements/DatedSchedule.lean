import Statements.WeightedAccount
import Statements.PricePlan

/-! Apply the dated price bound in the original time order.
The only signed total is the observed weighted sum outside U.
The precision denominator is fixed before the plan. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Travel Linear Linear.Ordered Linear.Ledger Linear.Timeline Retain Matrix
open Travel.Pricing

variable {d n P D L : ℕ} {K : Type} [Fintype K] {S : Positions d n P}
    {T O : Finset (Fin d)} {x : Stock d} {s : ℝ} {power : ℕ → ℕ}

noncomputable def discount (f : Fin n → Stock d) (a : ℕ → ℝ) :=
  List.ofFn (fun t => a t.val • f t)

namespace Schedule

variable (W : Schedule S D L O T x s power K)

noncomputable def terms (k : K) :=
  pricedTerm O (W.query k) (W.rate (W.date k)) (W.offset k)

noncomputable def sample (a : ℕ → ℝ) (k : K) :=
  a (W.date k) * W.weight k

noncomputable def load (a : ℕ → ℝ) :=
  ∑ k, W.sample a k * (W.word k).length

end Schedule

def DatedSchedule : Prop :=
  ∀ {d n P D L C E : ℕ} {K : Type} [Fintype K] {S : Positions d n P}
    {T O : Finset (Fin d)} {x : Stock d} {s : ℝ}
    (W : Schedule S D L O T x s (pricePower C E) K)
    (U : Finset (Fin d)) (a : ℕ → ℝ) (z : Stock d) (M F : ℝ),
    0 < n → U ⊆ T → T ⊆ O → PricePlan (d+1) (d+1) d (Fintype.card (Tests d P)) L C →
    1 ≤ E → Sample U x (List.ofFn W.moves) a M F → FixedOff U n W.rate a z →
    -(W.sample a ⬝ᵥ Shorten.costs W.terms) ≤
      C * ((W.sample a ⬝ᵥ Shorten.lengths W.terms) / E +
        d * (F+2*s) + d * M + travel (O \ U) [(discount W.moves a).sum])

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
