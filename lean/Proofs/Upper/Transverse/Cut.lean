import Proofs.Upper.Transverse.Plan
import Proofs.Upper.Transverse.Guard
import Proofs.Upper.Transverse.Cross

namespace VASS.Ordinary.Raw.Reward

open Transverse

theorem interval_cut : IntervalCut := by
  intro a
  obtain ⟨b,hb⟩ := Transverse.size a
  refine ⟨b,?_⟩
  intro d J π i j k σ L F _ hd hj hs hn K hF hW
  let W := room J i j
  let U := elementary a L
  have hK : Transverse.cap L U ≤ K := hb L
  have hk := (units L U).1.trans_le hK
  have hr : 1+π.total J.start J.finish ≤ W := (Nat.le_mul_of_pos_left _ hk).trans hW
  have h₀ : 1 ≤ W := by omega
  obtain ⟨h₁,h₂⟩ := plan hK h₀ (enough hs hF rfl)
  obtain ⟨u,w,v,x,y,he,hu,hw,hv,hug,hul,hvg,hvl,hg⟩ :=
    divide (k := k) (T := Transverse.pad L U*W) (N := demand L U*W) hj.run hj.updates hs.unit
      (by rw [hs.motion];omega)
  obtain ⟨C,hC,_⟩ := hs.chart
  have ht {x : Config d} {u v : List (Arc d)} := Transverse.guard (x := x) (u := u) (v := v) hd hj hs hn hC (hk.trans_le hF) (W := W) (U := U) rfl hr
  obtain ⟨hx,hX,hx',_⟩ := ht hu (hw.append hv) hug (by rw [gain_append];omega) h₂
  obtain ⟨hy,hY,_,hy'⟩ := ht (hu.append hw) hv (by rw [gain_append];omega) hvg h₂
  have ha := (units L U).2.2.1.trans hK
  have hh := relate hd hj.length hj.updates hs.proper hs.small hs.opposite hj.run le_rfl
  have h₃ := wide_lower U L W
  have h₄ := demand_ge U L W
  have hw' : W = max (work J.start i j) (work J.finish i j) := room_eq
  refine ⟨u,w,v,x,y,wide L*W,he,hu,hw,hv,?_,?_,Nat.le_mul_of_pos_left _ (Nat.succ_pos _),
    ?_,(Int.ofNat_le.mpr h₄).trans hg,?_⟩
  · exact funds (.inl (given hW hK hw' hh.1))
      (fun _ hi hj hm => (h₃.trans (hX _ hi hj (.inl hm))).trans (le_max_right ..))
      (Transverse.side hu hC hs.unit (Transverse.outside h₀ hug (by omega)) hx') ha
  · exact funds (.inr (given hW hK (hw'.trans (max_comm ..)) hh.2))
      (fun _ hi hj hm => (h₃.trans (hY _ hi hj (.inl hm))).trans (le_max_left ..))
      (Transverse.side hv hC hs.unit (Transverse.outside h₀ hvg (by omega)) hy') ha
  · rw [room_eq]
    exact max_le hx hy
  · exact fun _ hi hj he => le_min (h₄.trans (hX _ hi hj he)) (h₄.trans (hY _ hi hj he))

end VASS.Ordinary.Raw.Reward
