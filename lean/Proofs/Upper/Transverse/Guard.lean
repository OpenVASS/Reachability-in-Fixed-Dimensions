import Proofs.Upper.Transverse.Pay
import Proofs.Upper.Transverse.Sizes

namespace VASS.Ordinary.Raw.Reward.Transverse

open Chain Travel Journey
variable {d L M N B D E F K T X R H W P Q S A U V Y Z p q r b : ℕ} {J : Journey d}
    {G H' w u v c f g : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {C : Chart d} {x y z a : Config d} {σ : ℤ}

theorem guard (hd : d ≤ L) (hj : Served L J) (hs : Sector J π i j k σ F L)
    (hn : Distant (unpaid π J.graph) i k σ L) (hc : C.Valid J.graph π i k L)
    (hF : 0 < F) (hw : room J i j = W) (hr : 1+π.total J.start J.finish ≤ W)
    (hu : Run J.graph J.start u x) (hv : Run J.graph x v J.finish)
    (hg : ((pad L U*W : ℕ) : ℤ) ≤ gain k σ u)
    (hh : ((pad L U*W : ℕ) : ℤ) ≤ gain k σ v)
    (hδ : (demand L U+err L)*W ≤ distance J) :
    work x i j ≤ wide L*W ∧
    (∀ l, l ≠ i → l ≠ j → ActiveAt J.graph π l → demand L U*W ≤ x.stock l) ∧
    (∀ l, (C.direction k*effect u l - slope C σ l * gain k σ u).natAbs ≤ err L*W) ∧
    (∀ l, (C.direction k*effect v l - slope C σ l * gain k σ v).natAbs ≤ err L*W) := by
  rw [room_eq] at hw
  have hx : work J.start i j ≤ W := by omega
  have hy : work J.finish i j ≤ W := by omega
  have h₀ := Range.price_sub hs.proper hu hv
  have h₁ : work x i j ≤ wide L*W := high hr hx
    (relate hd hj.length hj.updates hs.proper hs.small hs.opposite hu h₀.1).1
  have he : W ≤ wide L*W := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h₂ := (show x.stock i ≤ work x i j from le_max_left ..).trans h₁
  have h₃ := deviation hd hj.length hj.updates hs.proper hs.small hc hs.unit hu (by omega)
    (((show J.start.stock i ≤ work J.start i j from le_max_left ..).trans hx).trans he) h₂
  have h₄ := deviation hd hj.length hj.updates hs.proper hs.small hc hs.unit hv (by omega) h₂
    (((show J.finish.stock i ≤ work J.finish i j from le_max_left ..).trans hy).trans he)
  refine ⟨h₁,?_,h₃,h₄⟩
  intro l hi hj ha
  rw [pad,add_mul,mul_assoc] at hg hh
  apply pay hc.pos (hc.small k) (hu.effect_eq l) (hv.effect_eq l) (h₃ l) (h₄ l) hg hh
  intro hz
  have hz' : C.direction l = 0 := (mul_eq_zero.mp hz).resolve_right
    (by have := hs.unit;omega)
  rw [add_mul] at hδ
  exact hδ.trans (transverse_rule J π i j k l σ F L C hF hs hn hc hi hj hz' ha)

end VASS.Ordinary.Raw.Reward.Transverse
