import Proofs.Upper.Dyadic.Half

namespace VASS.Ordinary.Raw.Dyadic

variable {k F m n P a b c D N x y i j r s E U : ℕ}

theorem savings (hr : r ≤ D) (hg : a ≤ min x y) :
    D*a + min r (D-r) * max x y ≤ 2*((D-r)*x + r*y) := by
  have h₁ : D*a ≤ (D-r)*x+r*y := by
    have hh := Nat.add_le_add (Nat.mul_le_mul_left (D-r) (le_min_iff.mp hg).1)
      (Nat.mul_le_mul_left r (le_min_iff.mp hg).2)
    rw [← add_mul,Nat.sub_add_cancel hr] at hh
    exact hh
  have h₂ : min r (D-r) * max x y ≤ (D-r)*x+r*y := by
    rcases le_total x y with h|h
    · rw [max_eq_right h]
      exact (Nat.mul_le_mul_right _ (min_le_left ..)).trans (Nat.le_add_left ..)
    · rw [max_eq_left h]
      exact (Nat.mul_le_mul_right _ (min_le_right ..)).trans (Nat.le_add_right ..)
  omega

theorem unit_cost (hp : 0 < P) (hs : P*s ≤ P+U)
    (he : P*P*E ≤ period P m*(2*allowance P+U)) :
    P*P*(period P m*4 + E + s*2^m) ≤
      period P m*(P*P*(4+2*allowance P+P)+2*U) := by
  have h₁ : P*P*(s*2^m) ≤ period P m*(P+U) := by
    rw [show P*P*(s*2^m) = P*2^m*(P*s) by ring]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) hs
  have h₂ := Nat.le_mul_of_pos_left (2*allowance P+P) (Nat.mul_pos hp hp)
  rw [mul_add,mul_add,mul_left_comm (P*P) (period P m)]
  apply le_trans (Nat.add_le_add (Nat.add_le_add le_rfl he) h₁)
  rw [← mul_add,← mul_add,mul_add (P*P) (4+_),mul_add (P*P) 4]
  rw [mul_add] at h₂
  exact Nat.mul_le_mul_left _ (by omega)

theorem funding {M : ℕ} (hf : 2^m ≤ F*M) :
    4*period (grain k F) m*(k*k) ≤ grain k F * grain k F * M := by
  let P := grain k F
  have hb : 8*F*(k*k) ≤ P := Nat.le_succ _
  calc
    _ = P*(8*2^m*(k*k)) := by change 4*period P m*(k*k) = _;unfold period;ring
    _ ≤ P*(8*(F*M)*(k*k)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hf))
    _ = P*(8*F*(k*k))*M := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)

end VASS.Ordinary.Raw.Dyadic
