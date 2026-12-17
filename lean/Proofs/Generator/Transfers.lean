import Proofs.Generator.Exponential

/-! Section 6. The two coefficients of (21) price separately the scale
still waiting for the plus trees and the scale waiting to come back. -/

namespace VASS.Gen.Second

def rho (N : ℕ) : ℚ := 1 / (100*(N+2))

theorem rho_pos (N : ℕ) : 0 < rho N := by unfold rho;positivity
theorem rho_small (N : ℕ) : rho N ≤ 1/4 := by
  apply one_div_le_one_div_of_le (by norm_num)
  linarith [Nat.cast_nonneg (α := ℚ) N]

theorem rho_gap {l : Digits} {N : ℕ} (h : l.length ≤ N) (x : ℕ) :
    rho N * (gap (x::l)/2) ≤ plusGap x l / 8 := by
  have hp := plus_pos x l
  have he : (l.length : ℚ) ≤ N := by exact_mod_cast h
  unfold rho
  field_simp
  linarith [plus_bound x l,mul_le_mul_of_nonneg_right he hp.le,
    mul_nonneg (Nat.cast_nonneg (α := ℚ) N) hp.le]

structure Coeff where
  γ : ℚ
  b : ℚ
  c : ℚ
  ρ : ℚ

namespace Coeff

def a (w : Coeff) (n : ℕ) :=
  (w.γ*n/2 + w.ρ*(w.b*half n-w.c))/(n+1)

def t (w : Coeff) : ℕ → ℚ
  | 0 => 0
  | n+1 => 4/3*(w.a (n+1)-w.γ/4)

def prices (w : Coeff) (U : ℚ) (m n : ℕ) : Prices := ⟨U+w.a m,U+w.t n,U-w.c⟩

structure OK (w : Coeff) (n : ℕ) : Prop where
  pos : 0 < w.γ
  bpos : 0 < w.b
  cpos : 0 ≤ w.c
  rpos : 0 < w.ρ
  small : w.ρ ≤ 1/4
  rb : w.ρ*w.b ≤ w.γ/8
  cb : w.c ≤ w.b*half n

variable {w : Coeff} {m n : ℕ}

theorem OK.down (h : w.OK n) (hle : m ≤ n) : w.OK m :=
  {h with cb := h.cb.trans (mul_le_mul_of_nonneg_left (half_anti hle) h.bpos.le)}

theorem OK.c_le (h : w.OK n) : w.c ≤ w.b :=
  h.cb.trans (mul_le_of_le_one_right h.bpos.le (half_le _))

theorem OK.rc (h : w.OK n) : w.ρ*w.c ≤ w.γ/8 :=
  (mul_le_mul_of_nonneg_left h.c_le h.rpos.le).trans h.rb

@[simp] theorem a_zero (w : Coeff) : w.a 0 = w.ρ*(w.b-w.c) := by simp [a]
@[simp] theorem t_zero (w : Coeff) : w.t 0 = 0 := rfl

theorem a_eq (w : Coeff) (n : ℕ) :
    w.a n = w.γ*theta n + w.ρ*(w.b*half n-w.c)/(n+1) := by
  unfold a theta
  field_simp

theorem OK.a_low (h : w.OK n) : w.γ*theta n ≤ w.a n := by
  rw [a_eq]
  exact le_add_of_nonneg_right (div_nonneg (mul_nonneg h.rpos.le (sub_nonneg.mpr h.cb))
    (by positivity))

theorem OK.a_nn (h : w.OK n) : 0 ≤ w.a n :=
  (mul_nonneg h.pos.le (theta_nn _)).trans h.a_low

theorem OK.a_high (h : w.OK n) : w.a n ≤ w.γ/2 := by
  unfold a
  field_simp
  have hb := mul_le_of_le_one_right h.bpos.le (half_le n)
  linarith [h.rb,h.pos,mul_le_mul_of_nonneg_left (sub_le_self _ h.cpos |>.trans hb) h.rpos.le]

theorem OK.t_nn (h : w.OK n) : 0 ≤ w.t n := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    rw [t]
    linarith [h.a_low,mul_le_mul_of_nonneg_left (theta_succ_ge n) h.pos.le]

theorem OK.t_le (h : w.OK n) : w.t n ≤ w.a n := by
  cases n with
  | zero => exact h.a_nn
  | succ n => rw [t];linarith [h.a_high,h.pos]

theorem transfer (w : Coeff) (n : ℕ) :
    w.a (n+1) = w.γ/4 + 3*w.t (n+1)/4 := by rw [t];ring

theorem return_eq (w : Coeff) (n : ℕ) :
    3*w.t (n+1)/4 * ((↑(n+1:ℕ):ℚ)+1) =
      ((↑(n+1:ℕ):ℚ)*w.a n - w.ρ*w.c)/2 := by
  rw [t,a,a,half_succ]
  push_cast
  field_simp
  ring

theorem OK.a_inc (h : w.OK (n+1)) : w.a n ≤ w.a (n+1) := by
  have e : ((n:ℚ)+3)*half (n+1) ≤ 2 := by
    have hg : (n:ℚ)+1 ≤ 2^n := by exact_mod_cast pow_two_ge n
    rw [half,pow_succ]
    field_simp
    linarith [Nat.cast_nonneg (α := ℚ) n]
  have eq : ((n:ℚ)+1)*(n+2)*(w.a (n+1)-w.a n) =
      w.γ/2 + w.ρ*w.c - w.ρ*w.b*(((n:ℚ)+3)*half (n+1)) := by
    rw [a,a,half_succ]
    push_cast
    rw [show (n:ℚ)+1+1 = n+2 by ring]
    field_simp
    ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < ((n:ℚ)+1)*(n+2))
  rw [eq]
  linarith [h.pos,h.rb,mul_nonneg h.rpos.le h.cpos,
    mul_le_mul_of_nonneg_left e (mul_nonneg h.rpos.le h.bpos.le)]

theorem OK.t_inc (h : w.OK (n+1)) : w.t n ≤ w.t (n+1) := by
  cases n with
  | zero => exact h.t_nn
  | succ n =>
    have he := h.a_inc
    rw [t,t]
    linarith

theorem OK.base (h : w.OK n) : w.a 0 ≤ w.a n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (ih (h.down (Nat.le_succ _))).trans h.a_inc

theorem OK.good {U : ℚ} (h : w.OK n) (hu : w.c ≤ U) (hm : m ≤ n) :
    (w.prices U m n).Good :=
  ⟨add_nonneg (h.cpos.trans hu) (h.down hm).a_nn,
    add_nonneg (h.cpos.trans hu) h.t_nn,sub_nonneg.mpr hu⟩

/-- Error due to stopping the first ordinary tree early. -/
theorem OK.error (h : w.OK (n+1)) {Q X Z : ℚ} (hX : X ≤ Q)
    (hZ : Z ≤ (↑(n+1:ℕ):ℚ)*Q) :
    w.a n/2*Z - w.ρ*w.c/2*X - 3*w.t (n+1)/4*(X+Z) ≤
      (3/4-w.ρ/2)*(w.γ*(Q-X)) := by
  let r : ℚ := ↑(n+1:ℕ)
  let d := w.a n/2 - 3*w.t (n+1)/4
  have e : d*r = w.ρ*w.c/2 + 3*w.t (n+1)/4 := by
    unfold d r
    linarith [return_eq w n]
  have hd : 0 ≤ d := by
    apply nonneg_of_mul_nonneg_left _ (by unfold r;positivity : 0 < r)
    rw [e]
    linarith [h.t_nn,mul_nonneg h.rpos.le h.cpos]
  have hd' : d*r ≤ (3/4-w.ρ/2)*w.γ := by
    rw [e]
    linarith [h.rc,h.t_le,h.a_high,h.pos,mul_le_mul_of_nonneg_right h.small h.pos.le]
  have eq : w.a n/2*Z - w.ρ*w.c/2*X - 3*w.t (n+1)/4*(X+Z) = d*(Z-r*X) := by
    calc
      _ = d*Z - (w.ρ*w.c/2+3*w.t (n+1)/4)*X := by unfold d;ring
      _ = _ := by rw [← e];ring
  rw [eq]
  have le : Z-r*X ≤ r*(Q-X) := by rw [mul_sub];exact sub_le_sub hZ le_rfl
  exact (mul_le_mul_of_nonneg_left le hd).trans
    (by rw [← mul_assoc,← mul_assoc];exact mul_le_mul_of_nonneg_right hd' (sub_nonneg.mpr hX))

end Coeff

end VASS.Gen.Second
