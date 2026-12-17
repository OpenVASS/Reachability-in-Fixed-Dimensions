import Proofs.Upper.RecoveredPrices.Combine
import Proofs.Upper.FLTransfer.Roof

/-! Recover the omitted readings using equal projected ranks.
The same assignment gives the signed interval bound and the
single-segment estimate of LR §2. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Outer.RankSelection
open Travel Linear Linear.Ordered Linear.Ledger Linear.Grouping

variable {d n k m D H c b₀ : ℕ} {T R O U : Finset (Fin d)} {V : Space d}
    {x y z : Stock d} {p q u v w : List (Stock d)} {α β δ s W M F J : ℝ} {i : Fin d}
    {f : Fin n → Stock d} {ρ : ℕ → Stock d} {a b : ℕ → ℝ}

theorem economical_samples : EconomicalSamples := by
  intro c
  obtain ⟨b,hb⟩ := FL.roof_cost c
  refine ⟨b,?_⟩
  intro d n D V T x f ρ s hd hV hs h R hr he u v w hp W hw hroof
  have hpay : Ledger.Paid T x (u++v++w) := hp ▸ h.paid
  obtain ⟨U,_,hu,hm,hh,hc⟩ := FL.affine_roof hV hr he (h.sublist hp)
    hpay.first.last (hs.le.trans hw) hroof
  exact (h.segment hp hu hs hw _ hm hc (fun i hi p hp => hh p hp i hi)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hb d D hd)) (hs.le.trans hw))

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

theorem interval_prices : IntervalPrices :=
  Prices.both_estimates Prices.economical_samples

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
