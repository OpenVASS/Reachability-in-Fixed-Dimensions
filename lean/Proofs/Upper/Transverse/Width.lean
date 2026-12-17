import Proofs.Upper.Transverse.Theorem
import Proofs.Upper.Narrow.Width
import Statements.IntervalCut

namespace VASS.Ordinary.Raw.Reward.Transverse

open Chain Travel Journey
variable {d L M N B D E F K T X R H W P Q S A U V Y Z p q r b : ℕ} {J : Journey d}
    {G H' w u v c f g : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {C : Chart d} {x y z a : Config d} {σ : ℤ}

def work (x : Config d) (i j : Fin d) := max (x.stock i) (x.stock j)

theorem room_eq :
    room J i j = max (work J.start i j) (work J.finish i j) := by
  unfold room work
  omega

def offset (L : ℕ) := L*(L+L)+Chart.bound L

def scale (L : ℕ) := L+L+L+offset L+1

theorem relate (hd : d ≤ L) (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hp : π.Proper G) (hs : π.Small L) (ho : Opposite G π i j L)
    (hw : Run G x w y) (hr : π.total x y ≤ r) :
    work y i j ≤ scale L*(1+r)+scale L*work x i j ∧
    work x i j ≤ scale L*(1+r)+scale L*work y i j := by
  obtain ⟨a,b,t,ha,hb,hA,hB,ht,he⟩ := ho
  let f := fun z : Config d => (a : ℤ)*z.stock i+(b : ℤ)*z.stock j
  have small (z : Config d) : (work z i j : ℤ) ≤ f z := by
    have h₁ : (z.stock i : ℤ) ≤ (a : ℤ)*z.stock i :=
      le_mul_of_one_le_left (by omega) (by omega)
    have h₂ : (z.stock j : ℤ) ≤ (b : ℤ)*z.stock j :=
      le_mul_of_one_le_left (by omega) (by omega)
    unfold f work;omega
  have large (z : Config d) : f z ≤ ((scale L*work z i j : ℕ) : ℤ) := by
    have h₁ := Nat.mul_le_mul hA (show z.stock i ≤ work z i j from le_max_left ..)
    have h₂ := Nat.mul_le_mul hB (show z.stock j ≤ work z i j from le_max_right ..)
    have h₃ := Nat.add_le_add h₁ h₂
    rw [← add_mul] at h₃
    unfold f
    exact_mod_cast h₃.trans (Nat.mul_le_mul_right _ (show L+L ≤ scale L by unfold scale;omega))
  have hi : (f y - f x - t*(π.total x y : ℤ)).natAbs ≤ offset L :=
    Narrow.identity hd hl hv hp hs hA hB ht he hw
  have h₁ : (t*(π.total x y : ℤ)).natAbs ≤ scale L*r := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul (ht.trans (by unfold scale;omega)) hr
  have h₂ : offset L ≤ scale L := by unfold scale;omega
  have := small x
  have := small y
  have := large x
  have := large y
  rw [mul_add,mul_one]
  omega

theorem low (ht : 2*P*(1+r) ≤ W) (hw : W = max M N)
    (hh : N ≤ P*(1+r)+P*M) : W ≤ (2*P+1)*M := by
  rw [mul_assoc] at ht
  rw [add_mul,mul_assoc,one_mul]
  omega

theorem high (ht : 1+r ≤ W) (hm : M ≤ W)
    (hh : N ≤ P*(1+r)+P*M) : N ≤ (P+P+1)*W := by
  have := Nat.mul_le_mul_left P ht
  have := Nat.mul_le_mul_left P hm
  rw [add_mul,add_mul,one_mul]
  omega

end VASS.Ordinary.Raw.Reward.Transverse
