import Proofs.Upper.Transverse.Theorem
import Proofs.Upper.LineChart.Theorem

namespace VASS.Ordinary.Raw.Reward.Transverse

open Chain Travel Journey
variable {d L M N B D E F K T X R H W P Q S A U V Y Z p q r b : ℕ} {J : Journey d}
    {G H' w u v c f g : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {C : Chart d} {x y z a : Config d} {σ : ℤ}

def slope (C : Chart d) (σ : ℤ) (l : Fin d) := C.direction l * σ

def margin (L P : ℕ) := L*P+L*(1+L+L)+Chart.bound L

theorem deviation (hd : d ≤ L) (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hp : π.Proper G) (hs : π.Small L) (hc : C.Valid G π i k L)
    (hσ : σ.natAbs = 1) (hw : Run G x w y) (ht : 1+π.total x y ≤ W)
    (hx : x.stock i ≤ P*W) (hy : y.stock i ≤ P*W) (l : Fin d) :
    (C.direction k*effect w l - slope C σ l * gain k σ w).natAbs ≤ margin L P * W := by
  have h₁ := Chart.estimate hd hl hv hs.1 (hc.small k) (hc.small l) (hc.stride l) (hc.fee l)
    (i := i) (j := k) (l := l) (fun c ⟨⟨_,h⟩,_⟩ => hc.closed h _) hw.walk
  have h₂ : (C.stride l*effect w i).natAbs ≤ L*P*W := by
    rw [Int.natAbs_mul,mul_assoc]
    exact Nat.mul_le_mul (hc.stride l) (by have := hw.effect_eq i;omega)
  have h₃ : (C.fee l*cost π.row w).natAbs ≤ L*(1+L+L)*W := by
    rw [Int.natAbs_mul,mul_assoc]
    apply Nat.mul_le_mul (hc.fee l)
    apply (Chart.cost_le hw hp hs).trans
    have := Nat.le_mul_of_pos_right L (by omega : 0 < W)
    rw [add_mul,add_mul,one_mul]
    omega
  have he : C.direction k*effect w l - slope C σ l * gain k σ w =
      C.stride l*effect w i+C.fee l*cost π.row w+
        Chart.error π.row i k l (C.direction k) (C.direction l) (C.stride l) (C.fee l) w := by
    unfold Chart.error slope gain
    rcases show σ = 1 ∨ σ = -1 by omega with rfl|rfl <;> ring
  rw [he,margin,add_mul,add_mul]
  exact (Int.natAbs_add_le ..).trans (Nat.add_le_add
    ((Int.natAbs_add_le ..).trans (Nat.add_le_add h₂ h₃))
      (h₁.trans (Nat.le_mul_of_pos_right _ (by omega))))

theorem abs_unit {a b : ℤ} (ha : a ≠ 0) : b.natAbs ≤ (a*b).natAbs := by
  rw [Int.natAbs_mul]
  exact Nat.le_mul_of_pos_left _ (by omega)

theorem side (hw : Run G x w y) (hc : C.Valid G π i k L) (hσ : σ.natAbs = 1)
    (hg : (gain k σ w).natAbs ≤ H*W)
    (he : ∀ l, (C.direction k*effect w l - slope C σ l * gain k σ w).natAbs ≤ S*W) :
    distance (⟨G,w,x,y⟩ : Journey d) ≤ (S+L*H)*W := by
  apply Finset.sup_le
  intro l _
  change ((y.stock l : ℤ) - x.stock l).natAbs ≤ _
  rw [hw.effect_eq,add_sub_cancel_left,add_mul,mul_assoc]
  apply (abs_unit hc.pos.ne').trans
  have h := Int.natAbs_add_le (C.direction k*effect w l-slope C σ l*gain k σ w)
    (slope C σ l*gain k σ w)
  rw [sub_add_cancel] at h
  apply h.trans
  refine Nat.add_le_add (he l) ?_
  rw [Int.natAbs_mul,slope,Int.natAbs_mul,hσ,mul_one]
  exact Nat.mul_le_mul (hc.small l) hg

end VASS.Ordinary.Raw.Reward.Transverse
