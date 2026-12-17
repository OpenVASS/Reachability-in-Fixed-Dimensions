import Proofs.Upper.ShortCase.Finish
import Proofs.Upper.ShortCase.Bounds
import Proofs.Upper.Peel.Theorem
import Proofs.Upper.ReachLoop.Theorem

namespace VASS.Ordinary.Raw.Reward

open Closed

theorem short_rule : ShortRule := by
  obtain ⟨a,ha⟩ := Reversible.schedule
  obtain ⟨e,he⟩ := peel
  obtain ⟨t,ht⟩ := reach_loop
  obtain ⟨c,hc⟩ := limits a e t
  refine ⟨c,?_⟩
  rintro d J π i j k σ L F hL hd hj hS ⟨p,w,hw,hl⟩ B
  let K := elementary a L
  let H := elementary e L
  let b := depth K H
  let D := elementary t (L+request b)
  have hk : L ≤ K := (Nat.le_add_right ..).trans (elementary_ge ..)
  have hb : K ≤ b := by unfold b depth;omega
  have hD : L ≤ D := (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans (elementary_ge ..))
  have hn : w ≠ [] := by
    rintro rfl
    simpa [gain] using hw.2.2
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hc L
  rcases ha J L hd hj.length hj.updates hj.strong hj.run hj.paid b hb with hsh|⟨s,_⟩
  · exact .inl (hsh.mono h₁)
  rcases ht J L (request b) p w hd hj (hw.1.mono (Price.free_subset π _)) hn hl with
    hsh|⟨u,hu,hU,hx⟩
  · exact .inl (hsh.mono h₂)
  right
  intro R hR hr
  have hp : 0 < R := hL.trans_le (hD.trans (h₂.trans hR))
  have hm : B ≤ width J π i :=
    ((Nat.le_mul_of_pos_right _ hp).trans hr).trans (Nat.le_add_right ..)
  obtain ⟨q,hq,hg,hfee,hcost⟩ := amount (K := K) (b := b) (U := factor K H) (D := D)
    (hL.trans_le hk) hp ((Nat.mul_le_mul_right _ h₃).trans hr)
  have hq' : 0 < q := (Nat.succ_pos _).trans_le hq
  have hf : (u.length+q*Interior.low K)*L < π.total J.start J.finish :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.add_le_add_right hU _) hk) hfee
  obtain ⟨m,C,W,N,n,hC,hcount,hs,hW,hW',hkeep,hb',hy⟩ :=
    he J π i j k σ p w u L F _ hL hd hj hS hw hl hu
      (Nat.mul_pos hq' (by unfold Interior.low;omega)) hf
  obtain ⟨z,hz,hflat,hsmall,hclip,hloss,hval⟩ := hx N _ (h₂.trans hm) hkeep
  have h₆ : ratio K H*K ≤ b := (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  have h₇ : Dyadic.reserve (Logarithmic.scale K) (4*factor K H) ≤ b := Nat.le_add_left ..
  obtain ⟨A,hA⟩ := finish s hL hk hd hj hS h₆ h₇ (h₄.trans hm) hq hD hg hcost hC hcount hs
    hW hW' hb' hy hz hflat hsmall hclip hloss hval
  exact ⟨A,hA.enlarge h₅⟩

end VASS.Ordinary.Raw.Reward
