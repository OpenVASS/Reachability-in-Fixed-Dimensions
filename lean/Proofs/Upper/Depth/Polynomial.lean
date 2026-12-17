import Statements.Depth
import Mathlib.Tactic.Ring

/-! An explicit polynomial in the numerical graph parameters and
requested depth. Only its exponent depends on the number of sites. -/

namespace VASS.Ordinary.Depth

variable (q V A n : ℕ)

theorem recurrence : length q V A (n+1) =
    q*peak q V A (n+1)^(n+1) + 1 + length q V A n := rfl

theorem length_step : length q V A n ≤ length q V A (n+1) := by
  rw [recurrence]
  exact Nat.le_add_left _ _

theorem peak_step : peak q V A n ≤ peak q V A (n+1) := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    simp only [peak]
    exact Nat.succ_le_succ (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ (length_step q V A n))) _)

def exponent (i : ℕ) := (i+3)^(i+1)

theorem exponent_step : (exponent n+1)*(n+1)+1 ≤ exponent (n+1) := by
  have he : n+3 ≤ exponent n :=
    (pow_one _).ge.trans (Nat.pow_le_pow_right (by omega) (Nat.succ_pos _))
  calc
    _ ≤ exponent n * (n+1+3) := by
      rw [Nat.succ_mul,Nat.mul_add (exponent n) (n+1)]
      omega
    _ ≤ _ := by
      unfold exponent
      rw [pow_succ _ (n+1)]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

theorem peak_le_next (h : length q V A n+1 ≤ (q+V+A+3)^exponent n) :
    peak q V A (n+1) ≤ (q+V+A+3)^(exponent n+1) := by
  rw [pow_succ',peak]
  apply le_trans _ (Nat.mul_le_mul_left (q+V+A+3) h)
  have he := Nat.le_mul_of_pos_right A (show 0 < length q V A n+1 from Nat.succ_pos _)
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
  omega

theorem length_le : length q V A n+1 ≤ (q+V+A+3)^exponent n := by
  induction n with
  | zero =>
    simp only [length,exponent]
    exact (show q+1 ≤ q+V+A+3 by omega).trans
      ((pow_one _).ge.trans (Nat.pow_le_pow_right (by omega) (Nat.succ_pos _)))
  | succ n ih =>
    let B := q+V+A+3
    let e := (exponent n+1)*(n+1)
    have h₁ : peak q V A (n+1)^(n+1) ≤ B^e := by
      dsimp only [e,B]
      rw [pow_mul]
      exact Nat.pow_le_pow_left (peak_le_next q V A n ih) _
    have h₂ : length q V A n+1 ≤ B^e :=
      ih.trans (Nat.pow_le_pow_right (by omega) ((Nat.le_succ _).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))))
    have h₃ : 1 ≤ B^e := Nat.pow_pos (by dsimp [B];omega)
    rw [recurrence]
    apply le_trans _ (Nat.pow_le_pow_right (by omega) (exponent_step n))
    change _ ≤ B^(e+1)
    rw [pow_succ' B e]
    have he : (q+2)*B^e ≤ B*B^e := Nat.mul_le_mul_right _ (by dsimp [B];omega)
    rw [Nat.add_mul] at he
    have := Nat.mul_le_mul_left q h₁
    omega

theorem polynomial : Polynomial := by
  intro q V A i
  apply max_le
  · exact (Nat.le_succ _).trans ((length_le q V A i).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))
  exact (peak_step q V A i).trans (peak_le_next q V A i (length_le q V A i))

end VASS.Ordinary.Depth
