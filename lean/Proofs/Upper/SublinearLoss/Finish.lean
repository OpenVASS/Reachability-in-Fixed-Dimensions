import Proofs.Upper.SublinearLoss.Costs

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L D E M p N : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z z' : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O} {G₀ : Layout O} {m R T B q x y w c : ℝ} {Q : Finset Span}

namespace Loss

theorem initial (hm : 100 ≤ m) (hr : m ≤ R) (ht : R^(exponent n) ≤ T) :
    m*m ≤ T/R := by
  have h₀ : 1 ≤ R := by linarith
  have hm' : 0 ≤ m := by linarith
  have hp := zero_lt_one.trans_le h₀
  rw [le_div_iff₀ hp]
  calc
    _ ≤ R*R*R := mul_le_mul_of_nonneg_right (mul_self_le_mul_self hm' hr) hp.le
    _ = R^3 := by ring
    _ ≤ _ := le_trans (pow_le_pow_right₀ h₀ (Nat.le_trans (by decide : 3 ≤ 4) (four n))) ht

theorem Scale.final (h : Scale n m R T q x) : q^2*(4*q*x) + 3*(T/R^2)*2 ≤ T/R := by
  have h₀ : q^3*x ≤ T/R^2 := by
    rw [le_div_iff₀ (pow_pos h.rpos _),← h.value]
    linarith only [mul_le_mul_of_nonneg_left h.r2 (h.xpos.trans_le h.xx).le]
  have h₁ : R*(T/R^2) = T/R := by
    have hr := h.rpos
    field_simp
  have h₂ := mul_le_mul_of_nonneg_right h.rlarge (div_nonneg h.tpos.le (sq_nonneg R))
  linarith only [h₀,h₁,h₂,h.xpos.trans_le h.xx]

variable [Fintype I] [Fintype K] [Fintype O]

theorem finish_sum (h : Scale n m R T q x) (hx : Runs X G s U A m) (hd : s.divides Q)
    (hq : (Q.card:ℝ) ≤ q^2)
    (hr : ∀ r ∈ Q, -X.cost r ≤ 4*q*x*X.bill G s U A.precision +
        3*(T/R^2)*X.interior G r U A.precision) :
    -X.cost s ≤ T/R * X.bill G s U A.precision := by
  have h₁ := h.qpos
  have h₂ := h.xpos
  have h₃ := h.tpos
  have hf := hx.bill_nonneg A.precision
  have hi := hx.interior_sum hd A.precision
  have he := sum_le_sum hr
  rw [sum_neg_distrib,X.sum_cost hd,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at he
  exact he.trans <| le_trans (add_le_add (mul_le_mul_of_nonneg_right hq (by positivity))
    (mul_le_mul_of_nonneg_left hi (by positivity)))
    (by linarith only [mul_le_mul_of_nonneg_right h.final hf])

end Loss

end VASS.Ordinary.Travel.Pricing
