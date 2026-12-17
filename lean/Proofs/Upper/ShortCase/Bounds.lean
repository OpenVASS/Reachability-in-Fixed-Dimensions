import Proofs.Upper.ShortCase.Restore

namespace VASS.Ordinary.Raw.Reward.Closed

open Rounding Chain Reversible
variable {d m L M N B D E F K H T X R U V p q r b : ℕ} {J : Journey d}
    {G W w u v f : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {σ : ℤ} {C : Fin m → List (Arc d)} {n : Fin m → ℕ} {x y z a : Config d}

open Bounds

theorem limits (a e t : ℕ) : ∃ c, ∀ L,
    let K := elementary a L
    let H := elementary e L
    let b := depth K H
    let D := elementary t (L+request b)
    let B := elementary c L
    (markFactor b+1)*K ≤ B ∧ D ≤ B ∧ quota K b (factor K H) D ≤ B ∧
    Logarithmic.overhead (Logarithmic.scale K) b (factor K H) ≤ B ∧
    schemeCost D + expense K H b ≤ B := by
  have h := elementary_start (id : ℕ → ℕ)
  have hk := h.elementary a
  have hh := h.elementary e
  have hU := (Within.const 4).mul ((hh.mul hk).add (.const 1))
  have hW := (hk.low_bound.add (.const 1)).mul hk
  have hv := ((Within.const 2).mul ((Within.const 4).mul hW)).mul hh
  have hK := hk.add hk.carrier_bound
  have hb := (hk.add (hv.mul hk)).add (hK.dyadic_bound ((Within.const 4).mul hU))
  have hD := (h.add (((Within.const 2).mul hb.clipped_bound).mul hb.clipped_bound)).elementary t
  have hq := ((hD.add hb.minimum_bound).add
    ((Within.const 2).mul (hK.log_rate hb hU))).mul ((Within.const 2).mul hW)
  have hl := (((Within.const 1).add hk).add hk.low_bound).add hv
  have hi := ((((hk.add hb.clipped_bound.sheet_norm).add (.const 1)).add (.const 1)).add
    (hl.add hb.minimum_bound)).add (hk.log_cost hb hU)
  have ha := (Within.const 2).mul hD
  have hs := (hD.add (((Within.const 1).add ha).add (ha.mul hD))).mul hD
  obtain ⟨c,hc⟩ := (((((hb.mark_factor.add (.const 1)).mul hk).add hD).add hq).add
    (hK.log_overhead hb hU)).add (hs.add hi)
  refine ⟨c,?_⟩
  intro L K H b D B
  have : (markFactor b+1)*K + D + quota K b (factor K H) D +
      Logarithmic.overhead (Logarithmic.scale K) b (factor K H) +
      (schemeCost D+expense K H b) ≤ B := hc L
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

end VASS.Ordinary.Raw.Reward.Closed
