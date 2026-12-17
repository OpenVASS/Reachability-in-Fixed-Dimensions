import Proofs.Upper.Scheme.Encode

namespace VASS.Ordinary.Raw

open Bounds Chain

variable {k : ℕ}

theorem SchemeBase.model (h : SchemeBase k) : Base k := by
  obtain ⟨a,ha⟩ := h
  have he := (elementary_start (id : ℕ → ℕ)).elementary a
  have h₂ := (Within.const 2).mul he
  have hf : Within (elementaryFamily id) (fun L => Line.dataSize (elementary a L)) :=
    ((Within.const 1).add h₂).add (h₂.mul he)
  obtain ⟨c,hc⟩ := (he.add hf).mul he
  refine ⟨c,?_⟩
  rintro d J L T _ hd ⟨hl,hv,_,hw,_⟩ hk
  obtain ⟨m,hm,hs⟩ := ha _ _ _ _ L hd hl hv hk hw
  let b := elementary a L
  let B := b + Line.dataSize b
  have hL : L ≤ b := (Nat.le_add_right ..).trans (elementary_ge a L)
  have hB : d ≤ B := hd.trans (hL.trans (Nat.le_add_right ..))
  obtain ⟨s,A,hr,hn,hA⟩ := hs.encode hm (fun _ h i => (hv _ h i).trans hL)
    hB (Nat.le_add_left ..) T
  exact ⟨_,collapse hA hr ((Nat.mul_le_mul_left _ (hn.trans hm)).trans (hc L))⟩

theorem scheme_implication : SchemeImplication := by
  intro k h
  have hw := h.model.witness
  exact ⟨hw,hw.search,hw.all,hw.search.all⟩

end VASS.Ordinary.Raw
