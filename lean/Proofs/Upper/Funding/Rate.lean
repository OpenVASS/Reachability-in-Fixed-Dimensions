import Statements.Funding
import Proofs.Upper.LogInventory.Theorem
import Proofs.Upper.LinearMargin.Theorem

namespace VASS.Ordinary.Raw.Funding

open Rounding Chain Logarithmic Reversible
variable {d k H q b U R K L N M B m : ℕ} {G T W w u v : List (Arc d)}
    {x y z a c : Config d} {i l : Fin d} {S : Finset (Fin d)}
    {I : Type} [Fintype I] {C : I → List (Arc d)} {n r : I → ℕ}
    {J : Journey d} {A E : End d} {P : Sheet d}

def factor (k H : ℕ) := (Interior.cap k 1*k+1)*H

def level (k H : ℕ) := k + Dyadic.reserve (Logarithmic.scale k) (4*factor k H)

def quota (k b U : ℕ) :=
  2*Logarithmic.rate (Logarithmic.scale k) b U * (Interior.feeRate k + 1) + overhead (Logarithmic.scale k) b U + 1

theorem share (hr : 0 < R) (hb : quota k b U ≤ B) :
    (R+1)*Logarithmic.rate (Logarithmic.scale k) b U ≤ B*R ∧
    (R+1)*Logarithmic.rate (Logarithmic.scale k) b U * Interior.feeRate k < B*R ∧
    overhead (Logarithmic.scale k) b U ≤ B*R := by
  let Z := Logarithmic.rate (Logarithmic.scale k) b U
  have h₁ := Nat.mul_le_mul_right R hb
  have h₂ : (R+1)*Z*(Interior.feeRate k+1) ≤ 2*Z*(Interior.feeRate k+1)*R := by
    rw [show 2*Z*(Interior.feeRate k+1)*R = (2*R)*Z*(Interior.feeRate k+1) by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  unfold quota at h₁
  rw [add_mul,add_mul,one_mul] at h₁
  rw [mul_add,mul_one] at h₂
  have h₃ := Nat.le_mul_of_pos_right (overhead (Logarithmic.scale k) b U) hr
  unfold Z at *
  exact ⟨by omega,by omega,by omega⟩

theorem pay (h₀ : 0 < distance J) (hq : q ≤ distance J) (hZ : N ≤ k)
    (hs : single C ≤ k)
    (hb : ∀ z, n z ≤ (distance J+k*k)*Interior.expansion k + q*Interior.low k*N)
    (ho : overhead (Logarithmic.scale k) b (factor k H) ≤ distance J)
    (hf : distance J ≤ H*max (J.start.stock l) (J.finish.stock l)) :
    total C n + overhead (Logarithmic.scale k) b (factor k H) ≤
      factor k H*(J.start.stock l + J.finish.stock l) := by
  have h₁ : Linear.Bounded (distance J*Interior.cap k 1) n := by
    intro z
    apply le_trans (hb z)
    apply le_trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right N (Nat.mul_le_mul_right (Interior.low k) hq)) _)
    exact Interior.increase (J := J) h₀ (by rw [mul_one]) hZ le_rfl
  have h₂ : distance J ≤ H*(J.start.stock l + J.finish.stock l) :=
    hf.trans (Nat.mul_le_mul_left _ (by omega))
  apply le_trans (Nat.add_le_add (total_bound h₁ hs) ho)
  rw [factor,mul_assoc (_+1) H,show distance J*Interior.cap k 1*k+distance J =
    (Interior.cap k 1*k+1)*distance J by ring]
  exact Nat.mul_le_mul_left _ h₂

end VASS.Ordinary.Raw.Funding
