import Proofs.Upper.Variation.Estimate

namespace VASS.Ordinary.Raw.Reward.Range

open Chain Travel Journey
variable {d L M N B D E F K T X R H p q r b : ℕ} {J : Journey d}
    {G W w u v c f g : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {x y z a : Config d} {σ : ℤ}

open Bounds

def factor (L : ℕ) := Chart.multiplier L * (1+fence L+(L+1)*(fence L+1)*L)

theorem size (L M r : ℕ) : variation L M r ≤ factor L*(1+r)*(1+r+M) := by
  dsimp only [variation,charge,factor]
  rw [mul_assoc (Chart.multiplier L),mul_assoc (Chart.multiplier L)]
  apply Nat.mul_le_mul_left
  ring_nf
  omega

theorem factor_bound : Within (elementaryFamily id) factor := by
  have h := elementary_start (id : ℕ → ℕ)
  have hm := (Chart.allowance.add (h.mul (h.add h))).add h
  have hf := (((h.add h).add h).add (h.mul (h.add h))).add Chart.allowance
  exact hm.mul (((Within.const 1).add hf).add
    (((h.add (.const 1)).mul (hf.add (.const 1))).mul h))

theorem variation_rule : VariationRule := by
  obtain ⟨a,ha⟩ := factor_bound
  refine ⟨a,?_⟩
  intro d J π i j k σ L F hd hj hs hn r
  obtain ⟨C,hC,_⟩ := hs.chart
  have hu : J.start.stock i ≤ room J i j :=
    (le_max_left ..).trans (le_max_left ..)
  have hv : J.start.stock j ≤ room J i j :=
    (le_max_left ..).trans (le_max_right ..)
  have h := effects hd hj.length hj.updates hs.proper hs.small hs.opposite
    hs.unit hn hC hj.run le_rfl hu hv (by rw [hs.motion];omega)
  intro u v h' l
  exact (h u v h' l).trans ((size ..).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (ha L))))

end VASS.Ordinary.Raw.Reward.Range
