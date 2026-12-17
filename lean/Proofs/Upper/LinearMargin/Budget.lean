import Proofs.Upper.LinearMargin.Dichotomy
import Proofs.Upper.LinearMargin.Model
import Proofs.Upper.Reversible.Theorem

namespace VASS.Bounds.Within

open Ordinary.Raw.Interior

variable {α : Type} {F : Family α} {g : α → ℕ}

theorem expansion_bound (h : Within F g) : Within F (fun x => expansion (g x)) := by
  have hr := h.add ((Within.const 2).mul h)
  exact h.mul (hr.mul (hr.box_bound h (h.mul h)))

theorem price_bound (h : Within F g) : Within F (fun x => priceBound (g x)) :=
  (h.add ((Within.const 2).mul (h.mul (h.mul (h.mul h))))).add (.const 1)

theorem low_bound (h : Within F g) : Within F (fun x => low (g x)) :=
  (Within.const 2).mul ((Within.const 1).add h)

theorem minimum_bound (h : Within F g) : Within F (fun x => minimum (g x)) :=
  ((Within.const 2).mul h.end_factor).add (.const 1)

theorem fee_bound (h : Within F g) : Within F (fun x => feeRate (g x)) :=
  (h.low_bound.add (.const 1)).mul h.price_bound

end VASS.Bounds.Within

namespace VASS.Ordinary.Raw.Interior

open Chain Reversible Rounding Linear

variable {d k b m q D M L N B R H U Z : ℕ} {J : Journey d} {G : List (Arc d)}
    {I : Type} [Fintype I] {C : I → List (Arc d)} {n r : I → ℕ}
    {p : Raw.Price d} {P : Sheet d} {x y : Stocking d}

open Bounds

theorem budget (a : ℕ) :
    ∃ c, ∀ L H,
      let k := elementary a L
      let b := depth k H
      let B := elementary c (L+H)
      size k b (cap k (denom k H)) ≤ B ∧ (markFactor b+1)*k ≤ B ∧
        2*minimum b*feeRate k ≤ B := by
  have h := elementary_start fun x : ℕ × ℕ => x.1+x.2
  have hk := (h.lower fun x => Nat.le_add_right x.1 x.2).elementary a
  have hH := h.lower fun x => Nat.le_add_left x.2 x.1
  have hd := (((Within.const 2).mul hH).mul hk.fee_bound).add (.const 1)
  have hu := ((hd.add (hk.mul hk)).mul hk.expansion_bound).add (hk.low_bound.mul hk)
  have hb := hk.add (hu.mul hk)
  have he := ((((Within.const 1).add hk).add hk.low_bound).add hu).add hb.minimum_bound
  have hs := (((hk.add hb.clipped_bound.sheet_norm).add (.const 1)).add (.const 1)).add he
  obtain ⟨c,hc⟩ := (hs.add ((hb.mark_factor.add (.const 1)).mul hk)).add
    (((Within.const 2).mul hb.minimum_bound).mul hk.fee_bound)
  refine ⟨c,?_⟩
  intro L H k b B
  have : size k b (cap k (denom k H)) + (markFactor b+1)*k +
    2*minimum b*feeRate k ≤ B := hc (L,H)
  exact ⟨by omega,by omega,by omega⟩

end VASS.Ordinary.Raw.Interior
