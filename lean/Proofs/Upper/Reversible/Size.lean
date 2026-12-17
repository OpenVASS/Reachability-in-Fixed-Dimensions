import Proofs.Upper.Reversible.Null

namespace VASS.Ordinary.Raw.Reversible

open Rounding Journey

variable {d p q b t L B k N M D R : ℕ} {I : Type} [Fintype I]
    {C : I → List (Arc d)} {G H W T w u v : List (Arc d)}
    {x y z : Config d} {n m r : I → ℕ} {S : Finset (Fin d)}
    {J K : Journey d} {A E : End d} {P : Sheet d}

def factor (k : ℕ) := 1+(1+k)*k

def safety (k : ℕ) := k+factor k*k

def rounds (b N : ℕ) := 2*endFactor b + N

def lengthFactor (b : ℕ) := 2*endFactor b + rounds b 1*(b+b) + b

theorem sum_le (hr : Neutral C r k) (hs : single C ≤ k) (hn : ∀ i, n i ≤ t)
    (hm : ∀ i, m i ≤ n i + t*(1+k)*r i) (hb : safety k ≤ b) :
    total C m ≤ t*b := by
  have he : ∀ i, m i ≤ t*factor k := by
    intro i
    rw [factor,mul_add,mul_one,← mul_assoc t (1+k)]
    exact (hm i).trans (Nat.add_le_add (hn i) (Nat.mul_le_mul_left _ (hr.small i)))
  have hk : factor k*k ≤ b := (Nat.le_add_left ..).trans hb
  apply le_trans _ (Nat.mul_le_mul_left t hk)
  rw [← mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_left _ hs)
  rw [single,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (he i)

theorem cover (hp : 0 < t) (hs : single C ≤ b) (hT : T.length ≤ b)
    (hW : W.length ≤ b) (hn : total C n ≤ t*b) :
    reserve b t T W C n ≤ depthFactor b := by
  have h := Nat.div_le_div_right (c := t) hn
  rw [Nat.mul_div_cancel_left _ hp] at h
  rw [reserve,depthFactor]
  exact Nat.mul_le_mul_right _ (by omega)

theorem length_le (hN : 0 < N) (hu : u.length + v.length ≤ 2*endFactor b)
    (hT : T.length ≤ b) (hW : W.length ≤ b) (hn : total C n ≤ rounds b N*b) :
    u.length + (rounds b N*T.length + total C n + W.length) + v.length ≤
      lengthFactor b*N := by
  have h₁ : rounds b N ≤ rounds b 1*N := by
    have := Nat.le_mul_of_pos_right (2*endFactor b) hN
    rw [rounds,rounds,add_mul,one_mul]
    omega
  have h₂ := (Nat.mul_le_mul h₁ hT)
  have h₃ := hn.trans (Nat.mul_le_mul_right _ h₁)
  have h₄ := hu.trans (Nat.le_mul_of_pos_right _ hN)
  have h₅ := hW.trans (Nat.le_mul_of_pos_right _ hN)
  rw [lengthFactor,add_mul,add_mul]
  rw [mul_right_comm (rounds b 1) (b+b),mul_add]
  omega

end VASS.Ordinary.Raw.Reversible
