import Statements.PeakPart
import Proofs.Upper.Spine.Size

namespace VASS.Ordinary.Raw.Terminal

open Travel Finset

variable {d l z D S P R W T Q H K X r : ℕ} {G : List (Arc d)} {B : Part d}
    {m : Check d → Row d} {f : Check d → List (Arc d)} {s : List (Event d)}
    {a b : List (Check d)} {g : Row d} {i : Fin d}

/-- Increasing the travel input by one bit costs at most a factor
two in the additive error, uniformly over the native exponents. -/
theorem increment (X k : ℕ) (hk : k ≤ X) :
    (X+1)^k * (X-k) ≤ X^k * X := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.mul_le_mul_right X (ih (by omega))
    have he : (X+1)*(X-(k+1)) ≤ (X-k)*X := by
      let t := X-(k+1)
      have ht : X-k = t+1 := by unfold t;omega
      rw [ht,Nat.succ_mul,Nat.succ_mul,mul_comm X]
      unfold t
      omega
    rw [pow_succ,pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ he).trans (by rw [← mul_assoc];exact h)

namespace Scale

theorem allows (hs : Scale P R W S Q T) : S ≤ allowance S := by
  unfold allowance
  exact (pow_one S).ge.trans (hs.s_pow (by decide))

theorem input (hs : Scale P R W S Q T) : T*S + S*Q ≤ 2^(allowance S+1) := by
  rw [pow_succ,mul_comm S Q]
  have := Nat.mul_le_mul_right S hs.q_le
  have := hs.bits
  omega

theorem one_bit (hs : Scale P R W S Q T) (hk : K ≤ W) : (allowance S+1)^K ≤ 2^R := by
  let X := allowance S
  have hx : 2*K ≤ X := by
    calc
      _ ≤ S*S := Nat.mul_le_mul hs.positive (hk.trans hs.exponent)
      _ ≤ _ := (sq S).ge.trans (hs.s_pow (by decide))
  have ht : 0 < X := hs.spos.trans_le hs.allows
  have he := increment X K (by omega)
  have hh : (X+1)^K ≤ 2*X^K := by
    apply Nat.le_of_mul_le_mul_right _ ht
    calc
      _ ≤ (X+1)^K * (2*(X-K)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*((X+1)^K * (X-K)) := by ring
      _ ≤ 2*(X^K * X) := Nat.mul_le_mul_left _ he
      _ = _ := by ring
  calc
    _ ≤ 2*X^K := hh
    _ ≤ X^W*X := by
      rw [mul_comm 2]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right ht hk) (hs.positive.trans hs.allows)
    _ = S^(150*(W+1)) := by rw [← pow_succ];exact (pow_mul S 150 (W+1)).symm
    _ ≤ _ := hs.low

theorem small_travel (hs : Scale P R W S Q T) (hk : K ≤ W) :
    K*(S*Q) + (allowance S + 1)^K ≤ Q*S^3 := by
  apply le_trans _ (hs.charge (show 2 < 3 by decide) Q)
  refine Nat.add_le_add ?_ ?_
  · exact (Nat.mul_le_mul_right _ (hk.trans hs.exponent)).trans (le_of_eq (by ring))
  · have h : 2^R ≤ Q :=
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos hs.spos)).trans hs.affine
    exact ((hs.one_bit hk).trans h).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hs.spos))

theorem price (hs : Scale P R W S Q T) (hr : r ≤ S) :
    W*(T*r) + Q*S^3 ≤ T*S^4 := by
  have h₁ : W*(T*r) ≤ T*S^3 :=
    (Nat.mul_le_mul hs.exponent (Nat.mul_le_mul_left _ hr)).trans
      ((show S*(T*S) = T*S^2 by ring).le.trans
        (Nat.mul_le_mul_left _ (hs.s_pow (by decide))))
  exact (Nat.add_le_add h₁ (Nat.mul_le_mul_right _ hs.q_le)).trans (hs.charge (by decide) _)

theorem losses (hs : Scale P R W S Q T) : S*Q + Q*S^3 ≤ Q*S^4 := by
  have h₁ : S*Q ≤ Q*S^3 := by
    rw [mul_comm];exact Nat.mul_le_mul_left _ ((pow_one S).ge.trans (hs.s_pow (by decide)))
  exact (Nat.add_le_add_right h₁ _).trans (hs.charge (by decide) Q)

end Scale
end VASS.Ordinary.Raw.Terminal
