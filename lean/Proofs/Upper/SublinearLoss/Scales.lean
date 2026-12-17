import Proofs.Upper.SublinearLoss.Index

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L D E M p N : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z z' : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O} {G₀ : Layout O} {m R T B q x y w c : ℝ} {Q : Finset Span}

namespace Loss

/-- The two variation budgets are q³x and x. The coarser grid is
used for the suffix starting at the first small root price. -/
structure Scale (n : ℕ) (m R T q x : ℝ) : Prop where
  large : 100 ≤ m
  gain : m ≤ R
  coarse : (R^2)^(exponent n) ≤ q
  fine : (q^16)^(exponent n) ≤ T
  value : q^4*x = T

theorem scales (hm : 100 ≤ m) (hr : m ≤ R) (ht : R^(exponent (n+1)) ≤ T) :
    ∃ q x, Scale n m R T q x := by
  rw [next] at ht
  have hp : 0 < R := by linarith
  let q := (R^2)^(exponent n)
  have hq : 0 < q := by unfold q; positivity
  exact ⟨q,T/q^4,hm,hr,le_rfl,ht,mul_div_cancel₀ _ (by positivity)⟩

namespace Scale

theorem mpos (h : Scale n m R T q x) : 0 < m := lt_of_lt_of_le (by norm_num) h.large
theorem rpos (h : Scale n m R T q x) : 0 < R := h.mpos.trans_le h.gain
theorem rlarge (h : Scale n m R T q x) : 100 ≤ R := h.large.trans h.gain
theorem rone (h : Scale n m R T q x) : 1 ≤ R := le_trans (by norm_num) h.rlarge
theorem rsq (h : Scale n m R T q x) : R ≤ R^2 := by simpa using pow_le_pow_right₀ h.rone (by decide : 1 ≤ 2)

theorem r2 (h : Scale n m R T q x) : R^2 ≤ q := by
  have he := h.rone.trans h.rsq
  exact le_trans (by simpa only [pow_one] using
    pow_le_pow_right₀ he ((show 1 ≤ 4 by decide).trans (four n))) h.coarse

theorem rq (h : Scale n m R T q x) : R ≤ q := h.rsq.trans h.r2
theorem mq (h : Scale n m R T q x) : m ≤ q := h.gain.trans h.rq
theorem qpos (h : Scale n m R T q x) : 0 < q := h.mpos.trans_le h.mq
theorem qone (h : Scale n m R T q x) : 1 ≤ q := h.rone.trans h.rq
theorem qlarge (h : Scale n m R T q x) : 100 ≤ q := h.large.trans h.mq

theorem pow (h : Scale n m R T q x) {a b : ℕ} (hab : a ≤ b) : q^a ≤ q^b :=
  pow_le_pow_right₀ h.qone hab

theorem up (h : Scale n m R T q x) {a : ℕ} (ha : 1 ≤ a) : q ≤ q^a := by simpa using h.pow ha

theorem mx (h : Scale n m R T q x) : m ≤ x := by
  have h₁ := one_le_pow₀ (n:=16) h.qone
  have h₂ : q^16 ≤ T := by
    refine le_trans ?_ h.fine
    simpa only [pow_one] using pow_le_pow_right₀ h₁ ((show 1 ≤ 4 by decide).trans (four n))
  apply le_of_mul_le_mul_left _ (pow_pos h.qpos 4)
  rw [h.value]
  exact (mul_le_mul_of_nonneg_left h.mq (pow_nonneg h.qpos.le 4)).trans
    ((by rw [← pow_succ]; exact h.pow (by decide) : q^4*q ≤ q^16).trans h₂)

theorem xpos (h : Scale n m R T q x) : 0 < x := h.mpos.trans_le h.mx
theorem qt (h : Scale n m R T q x) : q^3*x ≤ T := by
  rw [← h.value]
  exact mul_le_mul_of_nonneg_right (h.pow (by decide)) h.xpos.le

theorem qx (h : Scale n m R T q x) : q*x ≤ q^3*x :=
  mul_le_mul_of_nonneg_right (h.up (by decide)) h.xpos.le

theorem xx (h : Scale n m R T q x) : x ≤ q^3*x := le_mul_of_one_le_left h.xpos.le (one_le_pow₀ h.qone)

theorem tpos (h : Scale n m R T q x) : 0 < T := h.xpos.trans_le (h.xx.trans h.qt)

theorem big_gain (h : Scale n m R T q x) : m ≤ q^16 := h.mq.trans (h.up (by decide))

end Scale

end Loss

end VASS.Ordinary.Travel.Pricing
