import Statements.Dyadic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace VASS.Ordinary.Raw.Dyadic

variable {k F m n P a b c D N x y i j r s E U : ℕ}

def width (P j : ℕ) := 2^(j/P-1)

def left (P : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => left P j + width P j

theorem left_mono (P : ℕ) : Monotone (left P) :=
  monotone_nat_of_le_succ fun j => by rw [left]; exact Nat.le_add_right ..

theorem block (ha : a ≤ P) :
    left P (b*P+a) = left P (b*P) + a*2^(b-1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hp : 0 < P := by omega
    rw [← Nat.add_assoc,left,ih (by omega),width,mul_comm b P,Nat.mul_add_div hp,
      Nat.div_eq_of_lt ha,add_zero,Nat.succ_mul,add_assoc]

theorem finish (P m : ℕ) : left P ((m+1)*P) = P*2^m := by
  induction m with
  | zero =>
    simpa only [Nat.zero_mul,Nat.zero_add,Nat.one_mul,left,Nat.zero_sub] using
      (block (b := 0) (le_refl P))
  | succ m ih =>
    rw [Nat.succ_mul (m+1),block le_rfl,ih,Nat.succ_sub_one,pow_succ,← add_mul]
    ring

theorem base_le (h : 0 < j/P) :
    P*width P j ≤ left P j := by
  rw [width,← finish,Nat.sub_add_cancel h]
  exact left_mono _ (Nat.div_mul_le_self ..)

theorem width_le : P*width P j ≤ P + left P j := by
  rcases Nat.eq_zero_or_pos (j/P) with h|h
  · simp [width,h]
  exact (base_le h).trans (Nat.le_add_left ..)

theorem absorb (a b : ℕ) (hb : 0 < b) : a*(b+1) ≤ a*(a+2) + 2^(b-1) := by
  by_cases h : b ≤ a+1
  · exact (Nat.mul_le_mul_left _ (by omega : b+1 ≤ a+2)).trans (Nat.le_add_right ..)
  let r := b-1-a
  have h₁ : b-1 = a+r := by unfold r;omega
  have h₂ : b+1 = a+2+r := by omega
  rw [h₂,h₁,mul_add,pow_add]
  exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.lt_two_pow_self.le)
    (Nat.lt_two_pow_self.le)) _

theorem index (hp : 0 < P) : P*P*j ≤ allowance P + left P j := by
  let b := j/P
  have hj : j ≤ (b+1)*P := (Nat.div_lt_iff_lt_mul hp |>.mp (Nat.lt_succ_self b)).le
  apply le_trans (Nat.mul_le_mul_left _ hj)
  rcases Nat.eq_zero_or_pos b with h|h
  · rw [h,zero_add,one_mul]
    unfold allowance
    exact (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_add_right ..)
  have hr := Nat.mul_le_mul_right P (absorb (P*P) b h)
  rw [add_mul,mul_assoc (P*P) (b+1),mul_assoc (P*P) (P*P+2),mul_comm (2^(b-1))] at hr
  exact hr.trans (Nat.add_le_add_left (base_le h) _)

end VASS.Ordinary.Raw.Dyadic
