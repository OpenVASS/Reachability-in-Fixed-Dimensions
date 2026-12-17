import Proofs.Upper.SublinearLoss.Scales

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L D E M p N : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z z' : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O} {G₀ : Layout O} {m R T B q x y w c : ℝ} {Q : Finset Span}

namespace Loss

namespace Scale

theorem spare (h : Scale n m R T q x) : m + 2 ≤ q := by
  nlinarith only [h.gain,h.rlarge,h.r2]

theorem capacity (h : Scale n m R T q x) (hc : c ≤ m) (a : ℕ) :
    2 + c*q^a ≤ q^(a+1) := by
  have h₀ := one_le_pow₀ (n:=a) h.qone
  have h₁ := mul_le_mul_of_nonneg_right
    (le_trans (add_le_add_left hc 2) h.spare) (zero_le_one.trans h₀)
  rw [pow_succ]
  linarith only [h₀,h₁]

theorem coarse_grid (h : Scale n m R T q x) (hc : c ≤ m) : 2+c*T/(q^3*x) ≤ q^2 := by
  have h₀ : 0 < q^3*x := h.xpos.trans_le h.xx
  rw [← h.value,show c*(q^4*x)/(q^3*x) = c*q^1 by
    rw [div_eq_iff h₀.ne']
    ring]
  exact h.capacity hc 1

theorem fine_grid (h : Scale n m R T q x) (hc : c ≤ m) : 2+c*T/x ≤ q^5 := by
  rw [← h.value,← mul_assoc,mul_div_cancel_right₀ _ h.xpos.ne']
  exact h.capacity hc 4

theorem refined (h : Scale n m R T q x) (hc : 1+2*c ≤ m) :
    m * ((1+2*c)*(2+T/x)) ≤ q^7 := by
  have h₀ : 2+T/x ≤ q^5 := by
    simpa using h.fine_grid (show (1:ℝ) ≤ m from le_trans (by norm_num) h.large)
  have hp := h.tpos
  have hx := h.xpos
  have hq := h.qpos
  calc
    _ ≤ m*(q*q^5) := mul_le_mul_of_nonneg_left
      (mul_le_mul (hc.trans h.mq) h₀ (by positivity) hq.le) h.mpos.le
    _ ≤ q*(q*q^5) := mul_le_mul_of_nonneg_right h.mq (by positivity)
    _ = _ := by ring

theorem high_price (h : Scale n m R T q x) : q^5*(T/q^16*q^7) = x := by
  have hp := h.qpos
  rw [← h.value]
  field_simp

theorem cheap (h : Scale n m R T q x) : T/q^16 ≤ x := by
  rw [div_le_iff₀ (pow_pos h.qpos _),← h.value,mul_comm x]
  exact mul_le_mul_of_nonneg_right (h.pow (by decide)) h.xpos.le

theorem removed (h : Scale n m R T q x) : q^3*x + m*x ≤ 2*(T/R^2) := by
  have h₀ : m*x ≤ q^3*x := (mul_le_mul_of_nonneg_right h.mq h.xpos.le).trans h.qx
  have h₁ : q^3*x ≤ T/R^2 := by
    rw [le_div_iff₀ (pow_pos h.rpos _),← h.value]
    have h₂ := mul_le_mul_of_nonneg_left h.r2 (h.xpos.trans_le h.xx).le
    linarith only [h₂]
  linarith only [h₀,h₁]

theorem floor (h : Scale n m R T q x) (he : 2*c+2 ≤ m) (hc : 0 ≤ c) :
    m+c*(q^3*x+m*x) ≤ (q^3*x)*m := by
  have hb := h.mx.trans h.xx
  have hm := (mul_le_mul_of_nonneg_right h.mq h.xpos.le).trans h.qx
  linarith only [mul_le_mul_of_nonneg_left hm hc,
    mul_le_mul_of_nonneg_right he (h.mpos.le.trans hb),hb,h.mpos]

end Scale

end Loss

end VASS.Ordinary.Travel.Pricing
