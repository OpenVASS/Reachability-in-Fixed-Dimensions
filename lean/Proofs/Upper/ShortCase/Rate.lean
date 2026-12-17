import Statements.ShortCase
import Proofs.Upper.Funding.Growth

namespace VASS.Ordinary.Raw.Reward.Closed

open Rounding Chain Reversible
variable {d m L M N B D E F K H T X R U V p q r b : ℕ} {J : Journey d}
    {G W w u v f : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {σ : ℤ} {C : Fin m → List (Arc d)} {n : Fin m → ℕ} {x y z a : Config d}

def factor (K H : ℕ) := 4*(H*K+1)
def unit (K : ℕ) := (Interior.low K + 1) * K
def ratio (K H : ℕ) := (2 * (4 * unit K)) * H

def depth (K H : ℕ) :=
  K + ratio K H*K + Dyadic.reserve (Logarithmic.scale K) (4*factor K H)

def request (b : ℕ) := 2*clipped b*clipped b

def reserve (K b U D : ℕ) :=
  D + Interior.minimum b + 2*Logarithmic.rate (Logarithmic.scale K) b U

def quota (K b U D : ℕ) :=
  reserve K b U D * (2*unit K)

theorem amount (hk : 0 < K) (hr : 0 < R) (h : quota K b U D * R ≤ r) :
    ∃ m : ℕ, Interior.minimum b ≤ m ∧
      (R+1)*Logarithmic.rate (Logarithmic.scale K) b U ≤ m ∧
      (D + m*Interior.low K)*K < r ∧ r ≤ m*(4*unit K) := by
  let W := 2*unit K
  let m := r/W
  let g := Logarithmic.rate (Logarithmic.scale K) b U
  have hu : 0 < unit K := Nat.mul_pos (Nat.succ_pos _) hk
  have hp : 0 < W := Nat.mul_pos (by decide) hu
  have hm : reserve K b U D * R ≤ m := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [mul_right_comm]
    exact h
  have hh : D+Interior.minimum b+2*g ≤ m := (Nat.le_mul_of_pos_right _ hr).trans hm
  have hm' : 0 < m := (Nat.succ_pos _).trans_le
    (by unfold Interior.minimum at *;omega : Interior.minimum b ≤ m)
  refine ⟨m,by omega,?_,?_,?_⟩
  · refine le_trans (b := (2*g)*R) ?_ ((Nat.mul_le_mul_right _ (Nat.le_add_left ..)).trans hm)
    rw [show 2*g*R = (2*R)*g by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  · have h₀ : (D+m*Interior.low K)*K ≤ m*unit K := by
      rw [unit,← mul_assoc,mul_add,mul_one]
      exact Nat.mul_le_mul_right _ (by omega)
    refine lt_of_le_of_lt h₀ (lt_of_lt_of_le ?_ (Nat.div_mul_le_self r W))
    change m*unit K < m*W
    exact Nat.mul_lt_mul_of_pos_left (by unfold W;omega) hm'
  · have h₁ := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self m)
    refine le_trans h₁.le ?_
    rw [show m*(4*unit K) = (2*m)*W by unfold W;ring]
    exact Nat.mul_le_mul_right _ (by omega)

end VASS.Ordinary.Raw.Reward.Closed
