import Proofs.Upper.Transverse.Cut
import Proofs.Upper.Transverse.Join
import Proofs.Upper.Narrow.Theorem

namespace VASS.Ordinary.Raw.Reward

open Bounds Chain

theorem interval_implication : IntervalImplication := by
  rintro ⟨s,b,hb⟩
  obtain ⟨a,e₀,ha⟩ := wide_implication
  obtain ⟨u,hu⟩ := interval_cut s
  obtain ⟨v,hv⟩ := ordinary_case u
  have h := elementary_start (id : ℕ → ℕ)
  have hl := h.elementary a
  have hm := hl.elementary u
  have hn := hl.elementary v
  obtain ⟨c,hc⟩ := (((hn.add (((hm.add (hl.elementary b)).add (.const b)).add
    (.const 6))).add (.const 1)).add hn).add (.const 1)
  obtain ⟨e,he⟩ := hm
  apply (ha (e+e₀) 0 (Nat.le_add_left ..)).mp
  refine ⟨c,?_⟩
  intro d J L π i j k σ hL hd hj hk _ _ hS hN
  let A := elementary a L
  let K := elementary u A
  let Q := elementary v A
  let D := K+elementary b A+b+6
  let r := π.total J.start J.finish
  let W := room J i j
  have hA : L ≤ A := (Nat.le_add_right ..).trans (elementary_ge ..)
  have hK : K ≤ elementary (e+e₀) L := (he L).trans (Budget.elementary_index (Nat.le_add_right ..) L)
  have hD : Q+D+1+Q+1 ≤ elementary c L := hc L
  have hQ : 6 ≤ D := Nat.le_add_left ..
  have hm : K ≤ D := by unfold D;omega
  change AtFactor WideRange J r W (elementary c L)
  by_cases hw : K*(1+r) ≤ W
  · have h₀ := hL.trans_le hA
    have h₁ := hd.trans hA
    have h₂ := hj.mono hA
    obtain ⟨u,w,v,x,y,M,heq,hU,hW,hV,⟨l,hl⟩,⟨m,hm⟩,hM,hM',hg,hs⟩ :=
      hu J π i j k σ A _ h₀ h₁ h₂ hS hN hK hw
    have h₃ := hv _ A l h₀ h₁ (h₂.cut (.nil _) hU (hW.append hV)) hk.le hl
    have h₄ := hv _ A m h₀ h₁ (h₂.cut (hU.append hW) hV (.nil _)) hk.le hm
    let I : Journey d := ⟨J.graph,w,x,y⟩
    have h₅ : AtFactor WideRange I r W D := by
      refine ⟨∅,by simp,?_⟩
      rintro B R hB hBD hR _ _ ⟨hr,hr'⟩
      have hp := Nat.pow_le_pow_right (show 0 < B by omega) (show b ≤ D by unfold D;omega)
      have ht : π.total x y ≤ r :=
        (Range.price_sub hS.proper hU hW).2.trans
          (Range.price_sub hS.proper (hU.append hW) hV).1
      obtain ⟨C,hC,_⟩ := hS.chart
      have hi := hb I π i j k σ A M B R h₀ h₁ (h₂.cut hU hW hV) hk
        hS.proper hS.small hS.opposite hS.unit ⟨C,hC⟩ hN.1 hS.two.1 hM' hg hs
        (by unfold D at hBD;omega) (by omega) (hp.trans hR) (ht.trans_lt hr) (hr'.trans hM)
      exact (hi.enlarge hp).realizes (J := I)
    have h₆ := (((AtFactor.of_ports h₃).join h₅).join (AtFactor.of_ports h₄)).enlarge hD
    rw [← heq] at h₆
    exact h₆
  · exact (no_space (J := J) hQ hm hw).enlarge (by omega)

end VASS.Ordinary.Raw.Reward
