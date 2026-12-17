import Statements.Normalization
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace VASS.Ordinary.Travel.Pricing.Shorten

namespace Scaling

variable {C E N J q s n j n' j' : ℕ}

structure Credit (C E N J q s n j : ℕ) : Prop where
  size : n ≤ q^s * N
  charge : j + C*n ≤ q^s * (J+C*N)
  fuel : s = 0 ∨
    2*E*C * (j+C*n) + s*(q^s*N) ≤ limit C E * (q^s*N)

theorem start (C E N J q : ℕ) : Credit C E N J q 0 N J :=
  ⟨by simp,by simp,Or.inl rfl⟩

theorem Credit.decrease (h : Credit C E N J q s n j)
    (hn : n' ≤ n) (hj : j' + C*n' ≤ j + C*n) : Credit C E N J q s n' j' :=
  ⟨hn.trans h.size,hj.trans h.charge,h.fuel.imp_right fun hf =>
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hj) _).trans hf⟩

theorem Credit.room (h : Credit C E N J q s n j) (hj : q^s*N < E*C*j) :
    2*E*C*C*n + (s+2)*(q^s*N) ≤ limit C E * (q^s*N) := by
  rcases h.fuel with he|he
  · have e := Nat.mul_le_mul_left (2*E*C*C) h.size
    rw [he,zero_add,limit,Nat.add_mul]
    rw [he] at e
    exact Nat.add_le_add_right e _
  · calc
      _ = 2*E*C*C*n + 2*(q^s*N) + s*(q^s*N) := by ring
      _ ≤ 2*E*C*C*n + 2*(E*C*j) + s*(q^s*N) :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hj.le) _) _
      _ = 2*E*C * (j+C*n) + s*(q^s*N) := by ring
      _ ≤ _ := he

theorem Credit.more (h : Credit C E N J q s n j) (hN : 0 < N) (hq : 0 < q)
    (hj : q^s*N < E*C*j) : s < limit C E := by
  have e := (Nat.le_add_left _ _).trans (h.room hj)
  exact Nat.lt_of_succ_lt (Nat.le_of_mul_le_mul_right e (Nat.mul_pos (pow_pos hq _) hN))

end Scaling

end VASS.Ordinary.Travel.Pricing.Shorten
