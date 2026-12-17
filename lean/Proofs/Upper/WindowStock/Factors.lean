import Proofs.Upper.WindowStock.Compare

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
    {Λ : Cuts} {l u₁ l₁ j₁ j₂ : ℕ} {ok : Span → Prop}
    {α β ω : ℝ} {u₂ n₀ j₀ j₃ : ℕ} {χ ψ : ℕ → ℝ}

namespace Limits

theorem rise_div (hl : 0 < L₀)
    (hy : q*L₀*w ≤ C^4*(T+L₀*f+q*L₀*Z)) :
    q*w ≤ C^4*(T/L₀+f+q*Z) := by
  apply le_of_mul_le_mul_left _ hl
  have he := mul_div_cancel₀ T hl.ne'
  linarith only [hy,congrArg (C^4*·) he]

theorem compare_factor (h : Limits A m C) (hz : 0 ≤ Z) (ht : 0 ≤ T)
    (hl : 0 < L₀) (hm : 0 ≤ M₀)
    (h₁ : M₀ ≤ C*(x+Z)) (h₂ : x ≤ C*(w+Z))
    (hy : C^10*L₀*w ≤ C^4*(T+L₀*M₀+C^10*L₀*Z)) :
    M₀ ≤ C^10*(Z+T/L₀) := by
  have hc := h.pos
  have h₃ : M₀ ≤ C^2*w + (C^2+C)*Z := by
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hc.le]
  have h₄ := rise_div hl hy
  have h₅ : 2*(C^16+C^12+C^11) ≤ C^20 := by
    have e := h.add_pow (by decide : 16 < 17) (by decide : 12 < 17)
    linarith only [e,h.add_pow (by decide : 17 < 18) (by decide : 11 < 18),
      h.twice (by decide : 18 < 20)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < C^10)
  linarith only [mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ C^10),
    mul_le_mul_of_nonneg_left h₄ (sq_nonneg C),
    mul_le_mul_of_nonneg_right h₅ hz,
    mul_le_mul_of_nonneg_right (h.twice (by decide : 6 < 10)) hm,
    mul_le_mul_of_nonneg_right (h.twice (by decide : 6 < 20)) (div_nonneg ht hl.le)]

theorem last_factor (h : Limits A m C) (hz : 0 ≤ Z) (ht : 0 ≤ T)
    (hl : 0 < L₀)
    (hy : C^32*L₀*w ≤ C^4*(T+L₀*M₀+C^32*L₀*Z)) :
    w ≤ M₀/C^28 + C^10*(Z+T/L₀) := by
  have hc := h.pos
  have h₁ : C^32*(M₀/C^28) = C^4*M₀ := by field_simp
  apply le_of_mul_le_mul_left _ (by positivity : 0 < C^32)
  linarith only [h₁,rise_div hl hy,
    mul_le_mul_of_nonneg_right (h.pow (by decide : 36 ≤ 42)) hz,
    mul_le_mul_of_nonneg_right (h.pow (by decide : 4 ≤ 42)) (div_nonneg ht hl.le)]

end Limits

end VASS.Ordinary.Travel.Pricing
