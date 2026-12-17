import Proofs.Upper.Normalization.Credit

namespace VASS.Ordinary.Travel.Pricing.Shorten

namespace Scaling

variable {C E N J q s n j n' j' : ℕ}

theorem Credit.pay (h : Credit C E N J q s n j) (hN : 0 < N)
    (hq : q = multiplier C E N J) (hj : j' ≤ j) :
    2*E*C*j' ≤ q * (q^s*N) := by
  have hq' : 2*E*C * (J + C*N) ≤ q := by rw [hq];exact Nat.le_succ _
  calc
    _ ≤ 2*E*C * (q^s*(J+C*N)) :=
      Nat.mul_le_mul_left _ ((hj.trans (Nat.le_add_right _ _)).trans h.charge)
    _ = (2*E*C * (J+C*N)) * q^s := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul hq' (Nat.le_mul_of_pos_right _ hN)

theorem Credit.repeat (h : Credit C E N J q s n j) (hN : 0 < N)
    (hq : q = multiplier C E N J) (hi : q^s*N < E*C*j)
    (hn : n' = q*n) (hj : j' ≤ j) : Credit C E N J q (s+1) n' j' := by
  have hp : 0 < q := by rw [hq];exact Nat.succ_pos _
  rw [hn]
  refine ⟨?_,?_,Or.inr ?_⟩
  · rw [pow_succ',mul_assoc]
    exact Nat.mul_le_mul_left _ h.size
  · calc
      _ ≤ q*j+C*(q*n) :=
        Nat.add_le_add_right (hj.trans (Nat.le_mul_of_pos_left _ hp)) _
      _ = q*(j+C*n) := by ring
      _ ≤ q*(q^s*(J+C*N)) := Nat.mul_le_mul_left _ h.charge
      _ = _ := by rw [pow_succ',mul_assoc]
  · rw [pow_succ',mul_assoc q (q^s) N, Nat.mul_add (2*E*C)]
    calc
      _ ≤ q*(q^s*N) + 2*E*C*(C*(q*n)) + (s+1)*(q*(q^s*N)) :=
        Nat.add_le_add_right (Nat.add_le_add_right (h.pay hN hq hj) _) _
      _ = q*(2*E*C*C*n + (s+2)*(q^s*N)) := by ring
      _ ≤ q*(limit C E * (q^s*N)) := Nat.mul_le_mul_left _ (h.room hi)
      _ = _ := by ac_rfl

end Scaling

end VASS.Ordinary.Travel.Pricing.Shorten
