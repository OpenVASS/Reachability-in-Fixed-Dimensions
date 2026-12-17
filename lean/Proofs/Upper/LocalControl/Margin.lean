import Proofs.Upper.LocalControl.Rank

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L D E M p N : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z z' : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O} {G₀ : Layout O} {m R T B q x y w c : ℝ} {Q : Finset Span}
    {C Z L₀ M₀ γ σ : ℝ} {Y₀ : Track d I J K O}
    {a₀ a₁ a₂ g f : ℝ} {u₀ v₀ : O → ℝ}
    {φ : ℕ → ℝ} {k₀ : ℕ} {g₀ : ℕ → Prop}

namespace Margin

theorem big (h : Margin A m C B L₀) : C^128 ≤ B := by
  have he : 1 ≤ Loss.exponent (Loss.steps A.width) :=
    (by decide : 1 ≤ 4).trans (Loss.four _)
  exact le_trans (by simpa using pow_le_pow_right₀ (one_le_pow₀ (n:=128) h.one) he) h.enough

theorem budget (h : Margin A m C B L₀) : C ≤ B := (h.up (by decide)).trans h.big

theorem bpos (h : Margin A m C B L₀) : 0 < B := h.pos.trans_le h.budget

theorem cutoff_ge (h : Margin A m C B L₀) : B ≤ L₀ := (le_mul_of_one_le_left h.bpos.le
  (one_le_pow₀ (n:=100) h.one)).trans_eq h.cutoff.symm

theorem c_le (h : Margin A m C B L₀) : C ≤ L₀ := h.budget.trans h.cutoff_ge

theorem lpos (h : Margin A m C B L₀) : 0 < L₀ := h.pos.trans_le h.c_le

theorem lone (h : Margin A m C B L₀) : 1 ≤ L₀ := h.one.trans h.c_le

theorem cpower (h : Margin A m C B L₀) {a : ℕ} (ha : a ≤ 128) :
    C^a ≤ L₀ := ((h.pow ha).trans h.big).trans h.cutoff_ge

theorem lpow (h : Margin A m C B L₀) {a : ℕ} (ha : 1 ≤ a) :
    L₀ ≤ L₀^a := by simpa using pow_le_pow_right₀ h.lone ha

theorem ratio (h : Margin A m C B L₀) (hx : L₀ ≤ x) :
    1 ≤ x/C^2 ∧ x/C^2 ≤ x ∧ x ≤ C^2*(x/C^2) ∧ m*(x/C^2) ≤ x/2 := by
  have hc := h.pos
  have hx' := h.lpos.trans_le hx
  have hq : 2*m ≤ C^2 := by linarith only [h.room,h.twice (by decide : 1 < 2)]
  have he := mul_div_cancel₀ x (by positivity : C^2 ≠ 0)
  refine ⟨(le_div_iff₀ (by positivity)).mpr (by simpa using (h.cpower (by decide : 2 ≤ 128)).trans hx),
    div_le_self hx'.le (one_le_pow₀ h.one),he.ge,?_⟩
  linarith only [he,mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ x/C^2)]

theorem variation (h : Margin A m C B L₀) :
    m ≤ C^120 ∧ (m*C^120)^(Loss.exponent (Loss.steps A.width)) ≤ L₀/C^2 := by
  have hc := h.pos
  have h₁ : m*C^120 ≤ C^128 := by
    exact (mul_le_mul_of_nonneg_right h.room (by positivity)).trans
      ((pow_succ' C 120).ge.trans (h.pow (by decide)))
  have h₂ : B ≤ L₀/C^2 := by
    rw [le_div_iff₀ (by positivity),h.cutoff,mul_comm]
    exact mul_le_mul_of_nonneg_right (h.pow (by decide)) h.bpos.le
  exact ⟨h.room.trans (h.up (by decide)),(pow_le_pow_left₀
    (mul_nonneg h.mpos.le (by positivity)) h₁ _).trans (h.enough.trans h₂)⟩

theorem saving (h : Margin A m C B L₀) : L₀/C^2/C^120*C^10 + 1 ≤ B := by
  have hc := h.pos
  have hL := h.lpos
  have h₁ := (h.ratio le_rfl).2.1
  have h₂ : L₀/C^120*C^10 ≤ B/2 := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num),h.cutoff]
    linarith only [mul_le_mul_of_nonneg_right (h.twice (by decide : 110 < 120)) h.bpos.le]
  linarith only [h.base,h.budget,h₂,mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right h₁ (by positivity : 0 ≤ C^120)) (by positivity : 0 ≤ C^10)]

theorem tighten (h : Margin A m C B L₀) : (2+L₀/C^2)*C^10 ≤ L₀^3 := by
  have h₁ : 2+L₀/C^2 ≤ L₀^2 := by
    nlinarith only [(h.ratio le_rfl).2.1,h.base.trans h.c_le]
  exact (mul_le_mul h₁ (h.cpower (by decide)) (pow_nonneg h.pos.le _) (sq_nonneg _)).trans_eq
    (by ring)

end Margin

end VASS.Ordinary.Travel.Pricing
