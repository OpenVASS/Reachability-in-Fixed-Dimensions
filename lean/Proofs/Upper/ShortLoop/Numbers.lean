import Statements.ShortLoop
import Proofs.Upper.Reward.Theorem

namespace VASS.Ordinary.Raw.Reward

open Journey
variable {d L M N B D E F t n p q r : ℕ} {J : Journey d}
    {G H w u v c : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {a b x y σ : ℤ}

namespace Join

/- The connector round trip has stride s and gain r. Use X*Y
round trips and compensate by adjusting the positive cycle. -/
def count (B : ℕ) := (B+B)+(B*B*(B+B)+B*B*(B+B))+1

def size (B : ℕ) := B*(count B+(B+B))+B*count B+B*B

theorem choose {X Y s r g h : ℤ} (hX : 0 < X) (hY : 0 < Y)
    (hX' : X.natAbs ≤ B) (hY' : Y.natAbs ≤ B)
    (hs : s.natAbs ≤ B+B) (hr : r.natAbs ≤ B+B) (hg : g.natAbs ≤ B)
    (hgood : 0 < X*h+Y*g) :
    ∃ a b m : ℕ, 0 < m ∧ a+b+m ≤ size B ∧
      (a : ℤ)*X-(b : ℤ)*Y+(m : ℤ)*s = 0 ∧
      0 < (a : ℤ)*g+(b : ℤ)*h+(m : ℤ)*r := by
  let N := (count B : ℤ)
  have hN : 0 < N := by unfold N count;positivity
  have hn : 0 ≤ N-s := by unfold N count;omega
  let a := Y*(N-s)
  let b := X*N
  let m := X*Y
  have ha : 0 ≤ a := mul_nonneg hY.le hn
  have hb : 0 ≤ b := mul_nonneg hX.le hN.le
  have hm : 0 < m := mul_pos hX hY
  refine ⟨a.toNat,b.toNat,m.toNat,by omega,?_,?_,?_⟩
  · have ha' : a.natAbs ≤ B*(count B+(B+B)) := by
      rw [show a = Y*(N-s) from rfl,Int.natAbs_mul]
      exact Nat.mul_le_mul hY' ((Int.natAbs_sub_le ..).trans
        (Nat.add_le_add (by unfold N;rw [Int.natAbs_natCast]) hs))
    have hb' : b.natAbs ≤ B*count B := by
      rw [show b = X*(count B : ℤ) from rfl,Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.mul_le_mul_right _ hX'
    have hm' : m.natAbs ≤ B*B := by
      rw [show m = X*Y from rfl,Int.natAbs_mul]
      exact Nat.mul_le_mul hX' hY'
    unfold size
    omega
  · rw [Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hb,Int.toNat_of_nonneg hm.le]
    unfold a b m
    ring
  · rw [Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hb,Int.toNat_of_nonneg hm.le]
    have h₁ : (Y*g*s).natAbs ≤ B*B*(B+B) := by
      rw [Int.natAbs_mul,Int.natAbs_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul hY' hg) hs
    have h₂ : (X*Y*r).natAbs ≤ B*B*(B+B) := by
      rw [Int.natAbs_mul,Int.natAbs_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul hX' hY') hr
    have h₃ := le_mul_of_one_le_right hN.le (by omega : (1 : ℤ) ≤ X*h+Y*g)
    rw [show a*g+b*h+m*r = N*(X*h+Y*g)-Y*g*s+X*Y*r by unfold a b m;ring]
    unfold N count at *
    omega

end Join
end VASS.Ordinary.Raw.Reward
