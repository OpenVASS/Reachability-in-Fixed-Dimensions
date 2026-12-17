import Proofs.Upper.StockSum.Sum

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

namespace Margin

theorem cost_term (h : Margin A m C B L₀) (hf : 0 ≤ f) (hm : 0 ≤ M₀)
    (ht : T ≤ 2*B*(C*M₀+3*f)+f) :
    4*C^31*(T/L₀) ≤ M₀+f := by
  have hb := h.bpos
  have hc := h.pos
  have hl := h.lpos
  rw [← mul_div_assoc,div_le_iff₀ hl,h.cutoff]
  have h₁ : 8*C^32 ≤ C^100 := by
    linarith only [mul_le_mul_of_nonneg_right h.base (by positivity : 0 ≤ C^32),
      h.pow (by decide : 33 ≤ 100),show 0 ≤ C^32 by positivity]
  have h₂ : 28*C^31 ≤ C^100 := by
    linarith only [mul_le_mul_of_nonneg_right h.base (by positivity : 0 ≤ C^31),
      h.pow (by decide : 32 ≤ 100),show 0 ≤ C^31 by positivity]
  linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4*C^31),
    mul_le_mul_of_nonneg_right h₁ (mul_nonneg hb.le hm),
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg hb.le hf),
    mul_le_mul_of_nonneg_right (h.one.trans h.budget) (by positivity : 0 ≤ C^31*f)]

theorem root_term (h : Margin A m C B L₀) (hm : 0 ≤ M₀) :
    4*C^21*(M₀/C^28) ≤ M₀ := by
  have hc := h.pos
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have ht : 4*C^21 ≤ C^28 := by
    linarith only [mul_le_mul_of_nonneg_right h.base (by positivity : 0 ≤ C^21),
      h.pow (by decide : 22 ≤ 28),show 0 ≤ C^21 by positivity]
  exact (mul_le_mul_of_nonneg_right ht hm).trans_eq (mul_comm ..)

theorem absorb (h : Margin A m C B L₀) (hf : 0 ≤ f) (hm : 0 ≤ M₀)
    (hz : 0 ≤ Z) (hz' : Z ≤ 3*f) (ht : 0 ≤ T)
    (ht' : T ≤ 2*B*(C*M₀+3*f)+f) (hn : (N:ℝ)+1 ≤ C^21)
    (hw : M₀ ≤ (N:ℝ)*f + ((N:ℝ)+1)*(M₀/C^28+C^10*(Z+T/L₀))) :
    M₀ ≤ C^32*f := by
  have hc := h.pos
  have hl := h.lpos
  have hn' : (N:ℝ) ≤ C^31 := le_trans (by linarith only [hn] : (N:ℝ) ≤ C^21)
    (h.pow (by decide))
  have h₁ := mul_le_mul_of_nonneg_right hn
    (by positivity : 0 ≤ M₀/C^28+C^10*(Z+T/L₀))
  have h₂ : 4*M₀ ≤ 2*M₀ + 16*C^31*f + f := by
    linarith only [hw,h₁,mul_le_mul_of_nonneg_right hn' hf,h.cost_term hf hm ht',
      h.root_term hm,mul_le_mul_of_nonneg_left hz' (by positivity : 0 ≤ C^31)]
  linarith only [h₂,mul_le_mul_of_nonneg_right h.base (by positivity : 0 ≤ C^31*f),
    le_mul_of_one_le_left hf (one_le_pow₀ (n:=31) h.one),hf]

end Margin

end VASS.Ordinary.Travel.Pricing
