import Proofs.Upper.Transverse.Sizes

namespace VASS.Ordinary.Raw.Reward.Transverse

open Chain Travel Journey
variable {d L M N B D E F K T X R H W P Q S A U V Y Z p q r b : ℕ} {J : Journey d}
    {G H' w u v c f g : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {C : Chart d} {x y z a : Config d} {σ : ℤ}

theorem enough (hs : Sector J π i j k σ F L) (hf : K ≤ F) (hw : room J i j = W) :
    K*W ≤ distance J := by
  have h (l) (hl : Unfunded J F l) :
      K*max (J.start.stock l) (J.finish.stock l) ≤ distance J :=
    (Nat.mul_le_mul_right _ hf).trans hl.2.le
  rw [← hw,room]
  rcases le_total (max (J.start.stock i) (J.finish.stock i))
    (max (J.start.stock j) (J.finish.stock j)) with he|he
  · rw [max_eq_right he];exact h _ hs.two.2.2.1
  · rw [max_eq_left he];exact h _ hs.two.2.1

theorem plan (hK : cap L U ≤ K) (hW : 1 ≤ W) (hδ : K*W ≤ D) :
    pad L U*W+L+(pad L U*W+L)+demand L U*W ≤ D ∧ (demand L U+err L)*W ≤ D := by
  have h := (Nat.mul_le_mul_right W ((units L U).2.2.2.trans hK)).trans hδ
  rw [add_mul,add_mul,add_mul] at h
  have hL := Nat.le_mul_of_pos_right L hW
  refine ⟨by omega,?_⟩
  have he : err L ≤ pad L U := Nat.le_add_left ..
  exact (Nat.mul_le_mul_right W
    (show demand L U+err L ≤ K by have := (units L U).2.2.2.trans hK;omega)).trans hδ

theorem outside (hW : 1 ≤ W)
    (hg : ((pad L U*W : ℕ) : ℤ) ≤ gain k σ w)
    (he : gain k σ w ≤ ((pad L U*W : ℕ) : ℤ)+L) :
    (gain k σ w).natAbs ≤ (pad L U+L)*W := by
  have := Nat.le_mul_of_pos_right L hW
  rw [add_mul]
  omega

theorem given (hW : K*(1+r) ≤ W) (hK : cap L U ≤ K)
    (hw : W = max M N) (h₁ : N ≤ scale L*(1+r)+scale L*M) :
    W ≤ floor L*M := by
  have h := (units L U).2.1.trans hK
  apply low _ hw h₁
  exact (Nat.mul_le_mul_right _ ((Nat.le_add_right ..).trans h)).trans hW

theorem wide_lower (U L W : ℕ) : W ≤ demand L U*W :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem demand_ge (U L W : ℕ) : U*(wide L*W) ≤ demand L U*W :=
  by rw [← mul_assoc];exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)

end VASS.Ordinary.Raw.Reward.Transverse
