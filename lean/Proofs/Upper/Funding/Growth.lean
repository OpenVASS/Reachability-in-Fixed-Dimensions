import Proofs.Upper.Funding.Rate

namespace VASS.Bounds.Within

open Ordinary.Raw Ordinary.Raw.Logarithmic

variable {α : Type} {F : Family α} {g h u : α → ℕ}

theorem carrier_bound (hk : Within F g) : Within F (fun x => carrierBound (g x)) := by
  have hh := hk.add ((Within.const 2).mul ((hk.mul hk).mul hk))
  exact ((Within.const 2).mul hh).add ((hh.add hk).mul hk)

theorem grain_bound (hk : Within F g) (hf : Within F h) :
    Within F (fun x => Dyadic.grain (g x) (h x)) :=
  (((Within.const 8).mul hf).mul (hk.mul hk)).add (.const 1)

theorem dyadic_bound (hk : Within F g) (hf : Within F h) :
    Within F (fun x => Dyadic.reserve (g x) (h x)) := by
  have hp := hk.grain_bound hf
  have ha := (hp.mul hp).mul (((hp.mul hp).add (.const 2)).mul hp)
  have hb := ((Within.const 4).add ((Within.const 2).mul ha)).add hp
  exact (((Within.const 2).mul hb).mul (hk.mul hk)).add (((Within.const 3).mul hk).mul hk)

theorem log_rate (hk : Within F g) (hb : Within F h) (hu : Within F u) :
    Within F (fun x => Logarithmic.rate (g x) (h x) (u x)) := by
  have hp := hk.grain_bound ((Within.const 4).mul hu)
  exact (((Within.const 2).mul hb.end_factor).add
    (((Within.const 2).mul ((hk.add (.const 3)).mul hp)).mul hk)).add (.const 1)

theorem log_overhead (hk : Within F g) (hb : Within F h) (hu : Within F u) :
    Within F (fun x => overhead (g x) (h x) (u x)) :=
  (Within.const 1).add (hu.mul ((Within.const 2).mul (hb.end_factor.mul hk)))

theorem log_cost (hk : Within F g) (hb : Within F h) (hu : Within F u) :
    Within F (fun x => Logarithmic.cost (g x) (h x) (u x)) := by
  have hK := hk.add hk.carrier_bound
  have hB := (hk.add hb.clipped_bound.sheet_norm).add (.const 1)
  have hs := (((Within.const 1).add ((Within.const 2).mul hB)).add hK).add hu
  exact hB.add ((hs.add (hK.log_rate hb hu)).add (hK.log_overhead hb hu))

end VASS.Bounds.Within

namespace VASS.Ordinary.Raw.Funding

open Rounding Chain Logarithmic Reversible
variable {d k H q b U R K L N M B m : ℕ} {G T W w u v : List (Arc d)}
    {x y z a c : Config d} {i l : Fin d} {S : Finset (Fin d)}
    {I : Type} [Fintype I] {C : I → List (Arc d)} {n r : I → ℕ}
    {J : Journey d} {A E : End d} {P : Sheet d}

open Bounds

theorem limits (a : ℕ) :
    ∃ c, ∀ L H,
      let k := elementary a L
      let b := level k H
      let U := factor k H
      let B := elementary c (L+H)
      (markFactor b + 1)*k ≤ B ∧ quota k b U ≤ B ∧ Logarithmic.cost k b U ≤ B := by
  have h := elementary_start fun x : ℕ × ℕ => x.1+x.2
  have hk := (h.lower fun x => Nat.le_add_right x.1 x.2).elementary a
  have hH := h.lower fun x => Nat.le_add_left x.2 x.1
  have hK := hk.add hk.carrier_bound
  have hc := (((Within.const 1).add (hk.mul hk)).mul hk.expansion_bound).add
    (hk.low_bound.mul hk)
  have hu := ((hc.mul hk).add (.const 1)).mul hH
  have hb := hk.add (hK.dyadic_bound ((Within.const 4).mul hu))
  have hq := ((((Within.const 2).mul (hK.log_rate hb hu)).mul
    (hk.fee_bound.add (.const 1))).add (hK.log_overhead hb hu)).add (.const 1)
  obtain ⟨c,hc⟩ := (((hb.mark_factor.add (.const 1)).mul hk).add hq).add (hk.log_cost hb hu)
  refine ⟨c,?_⟩
  intro L H k b U B
  have : (markFactor b + 1)*k + quota k b U + Logarithmic.cost k b U ≤ B := hc (L,H)
  exact ⟨by omega,by omega,by omega⟩

end VASS.Ordinary.Raw.Funding
