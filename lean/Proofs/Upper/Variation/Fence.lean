import Proofs.Upper.Variation.Frames
import Proofs.Upper.LineChart.Theorem

namespace VASS.Ordinary.Raw.Reward.Range

open Chain Travel Journey
variable {d L M N B D E F K T X R H p q r b : ℕ} {J : Journey d}
    {G W w u v c f g : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {x y z a : Config d} {σ : ℤ}

theorem price_sub (hp : π.Proper G) (hu : Run G x u y) (hv : Run G y v z) :
    π.total x y ≤ π.total x z ∧ π.total y z ≤ π.total x z := by
  have := hp.mono hu
  have := hp.mono hv
  unfold Price.total
  omega

def fence (L : ℕ) := (L+L)+L+L*(L+L)+Chart.bound L

theorem allowance (L M r : ℕ) :
    L*M+L*M+L*(r+(L+L))+Chart.bound L ≤ fence L*(1+r+M) := by
  have h₁ := Nat.mul_le_mul_left (L+L) (show M ≤ 1+r+M by omega)
  have h₂ := Nat.mul_le_mul_left L (show r ≤ 1+r+M by omega)
  have h₃ := Nat.le_mul_of_pos_right (L*(L+L)) (by omega : 0 < 1+r+M)
  have h₄ := Nat.le_mul_of_pos_right (Chart.bound L) (by omega : 0 < 1+r+M)
  unfold fence
  rw [add_mul,add_mul,add_mul,mul_add L r]
  rw [add_mul L L] at h₁
  omega

theorem stock {A C : ℕ} {t : ℤ}
    (ha : 0 < A) (hA : A ≤ L) (hC : C ≤ L) (ht : t.natAbs ≤ L)
    (hx : x.stock i ≤ M) (hy : x.stock j ≤ M) (hw : Run G x w y)
    (hc : (cost π.row w).natAbs ≤ r+(L+L))
    (he : ((A : ℤ)*effect w i - (-(C : ℤ)*effect w j + 0*effect w j +
      t*cost π.row w)).natAbs ≤ Chart.bound L) :
    y.stock i ≤ fence L*(1+r+M) := by
  have h₁ : (A : ℤ)*x.stock i ≤ ((L*M : ℕ) : ℤ) := by exact_mod_cast Nat.mul_le_mul hA hx
  have h₂ : (C : ℤ)*x.stock j ≤ ((L*M : ℕ) : ℤ) := by exact_mod_cast Nat.mul_le_mul hC hy
  have h₃ : (t*cost π.row w).natAbs ≤ L*(r+(L+L)) := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul ht hc
  have h₄ : 0 ≤ (C : ℤ)*y.stock j := by positivity
  have h₅ : (y.stock i : ℤ) ≤ (A : ℤ)*y.stock i :=
    le_mul_of_one_le_left (by omega) (by omega)
  rw [hw.effect_eq,mul_add] at h₄
  nth_rw 2 [hw.effect_eq] at h₅
  rw [mul_add] at h₅
  rw [neg_mul,zero_mul,add_zero] at he
  apply le_trans _ (allowance L M r)
  omega

theorem limit (hd : d ≤ L) (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hp : π.Proper G) (hs : π.Small L) (ho : Opposite G π i j L)
    (hw : Run G x w y) (hr : π.total x y ≤ r)
    (hi : x.stock i ≤ M) (hj : x.stock j ≤ M) :
    Limited G x w i (fence L*(1+r+M)) := by
  obtain ⟨A,C,t,ha,_,hA,hC,ht,he⟩ := ho
  rintro u v z rfl hu
  have h₁ := (price_sub hp hu (hw.cut_unique hu)).1.trans hr
  apply stock ha hA hC ht hi hj hu ((Chart.cost_le hu hp hs).trans
    (Nat.add_le_add_right h₁ _))
  exact Chart.estimate hd hl hv hs.1 (by simpa using hA)
    (b := -(C : ℤ)) (by simpa using hC) (by simp) ht (fun c hc => by
      have := he c hc
      rw [neg_mul,zero_mul,add_zero]
      omega) hu.walk

end VASS.Ordinary.Raw.Reward.Range
