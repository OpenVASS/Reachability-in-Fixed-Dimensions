import Proofs.Upper.Narrow.Extend
import Proofs.Upper.LineBound.Scale

namespace VASS.Ordinary.Raw.Bits

theorem Small.fixed_power {f : Input → ℕ} (h : Small f) (a : ℕ) :
    Small (fun x => (f x)^a) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c*a,fun x => by rw [pow_mul];exact Nat.pow_le_pow_left (hc x) _⟩

end VASS.Ordinary.Raw.Bits

namespace VASS.Ordinary.Raw.Reward.Narrow

open Bits Chain

def cap (L B : ℕ) := (width L (2^(B+1))+1)*B+B

theorem data (a b : ℕ) : ∃ u c, ∀ L B : ℕ, 6 ≤ B → L ≤ B →
    let M := cap L B
    let X := B^u+B
    M ≤ 2^X ∧ size M ≤ 2^X ∧ B*(X^a+(X^b+X)+X) ≤ B^c := by
  have h := Small.dim.wide
  have h₂ := h.mul h
  have h₃ := h.mul h₂
  have h₄ := h.mul h₃
  have ht := h.mul (Small.bits.add (.const 1)).exp
  have hc : Wide (fun x => Chart.bound x.dim) :=
    h₃.add ((h₃.add h₃).add (h.mul h₄))
  have hw := ((ht.add ht).add (h.mul (h.add h))).add hc
  have hm : Wide (fun x => cap x.dim x.bits) :=
    ((hw.add (.const 1)).mul Small.bits.wide).add Small.bits.wide
  have hq := hm.mul hm
  have hs : Wide (fun x => size (cap x.dim x.bits)) :=
    (((hq.add (.const 1)).mul hm).add (.const 1)).add hq
  obtain ⟨u,hu⟩ := (hm.add hs).bound
  have hx := (Small.power u).add Small.bits
  obtain ⟨c,hc⟩ := Small.bits.mul (((hx.fixed_power a).add ((hx.fixed_power b).add hx)).add hx)
  refine ⟨u,c,?_⟩
  intro L B hb hl M X
  have he : M+size M ≤ 2^(B^u) := hu ⟨B,L,hb,hl⟩
  have hh := he.trans (Gap.exp_mono (Nat.le_add_right _ B))
  exact ⟨(Nat.le_add_right ..).trans hh,(Nat.le_add_left ..).trans hh,hc ⟨B,L,hb,hl⟩⟩

end VASS.Ordinary.Raw.Reward.Narrow
