import Statements.Transverse
import Proofs.Upper.SelectAxis.Two
import Proofs.Upper.Reward.Free

namespace VASS.Ordinary.Raw.Reward.Transverse

open Chain Travel Journey
variable {d L M N B D E F K T X R H p q r b : ℕ} {J : Journey d}
    {G H' W w u v c f g : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {C : Chart d} {x y z a : Config d} {σ : ℤ}

theorem free_eq (hc : C.Valid G π i k L) (hz : C.direction l = 0)
    (hw : Walk (unpaid π G) p w p) :
    C.direction k * effect w l = C.stride l * effect w i := by
  rw [hc.closed (hw.mono (Price.free_subset π _)),hz,zero_mul,zero_add,
    Price.free_cost hw,sub_self,mul_zero,add_zero]

theorem equation (hc : C.Valid G π i k L) (hz : C.direction l = 0)
    (hw : SimpleCycle G w) :
    C.direction k * effect w l = C.stride l * effect w i + C.fee l * cost π.row w := by
  obtain ⟨⟨_,ht⟩,_⟩ := hw
  rw [hc.closed ht,hz,zero_mul,zero_add]

theorem stride (hp : π.Proper G) (hc : C.Valid G π i k L) (hz : C.direction l = 0)
    (ha : ActiveAt G π l) : C.stride l ≠ 0 := by
  intro he
  rcases ha with h|⟨p,w,hw,hn⟩
  · apply Selection.not_zero (t := C.fee l) h hp hc.pos
    intro c ht
    rw [equation hc hz ht,he,zero_mul,zero_add]
  · exact (mul_ne_zero hc.pos.ne' hn) (by rw [free_eq hc hz hw,he,zero_mul])

theorem mixed (hc : C.Valid G π i k L) (hz : C.direction l = 0)
    (hs : C.stride l ≠ 0) (hd : Distant (unpaid π G) i k σ L) :
    BothSigns G l := by
  obtain ⟨_,_,u,v,⟨hu,hv,hu',hv',_⟩,h₁,h₂,_⟩ := hd.2
  have h₃ : SimpleCycle G u := ⟨⟨_,h₁.mono (Price.free_subset π _)⟩,hu.2⟩
  have h₄ : SimpleCycle G v := ⟨⟨_,h₂.mono (Price.free_subset π _)⟩,hv.2⟩
  have hp := hc.pos
  rcases lt_or_gt_of_ne hs with h|h
  · refine ⟨⟨v,h₄,pos_of_mul_pos_right ?_ hp.le⟩,⟨u,h₃,neg_of_mul_neg_right ?_ hp.le⟩⟩
    · rw [free_eq hc hz h₂];exact mul_pos_of_neg_of_neg h hv'
    · rw [free_eq hc hz h₁];exact mul_neg_of_neg_of_pos h hu'
  · refine ⟨⟨u,h₃,pos_of_mul_pos_right ?_ hp.le⟩,⟨v,h₄,neg_of_mul_neg_right ?_ hp.le⟩⟩
    · rw [free_eq hc hz h₁];exact mul_pos h hu'
    · rw [free_eq hc hz h₂];exact mul_neg_of_pos_of_neg h hv'

end VASS.Ordinary.Raw.Reward.Transverse
