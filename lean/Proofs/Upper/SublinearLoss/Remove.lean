import Proofs.Upper.SublinearLoss.High

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L D E M p N : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z z' : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O} {G₀ : Layout O} {m R T B q x y w c : ℝ} {Q : Finset Span}

namespace Loss

variable [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]

theorem rescale (h : Scale n m R T q x) (hy : Removal X Y G s U P A s.lo m (q^3*x) (m*x))
    (he : 2*(A.expense:ℝ)+2 ≤ m) (hc : G.calm s U X.rate T) :
    Runs (Y.scale (q^3*x)⁻¹) G s (U \ P) A m ∧
    G.calm s (U \ P) (Y.scale (q^3*x)⁻¹).rate q := by
  have hb : 0 < q^3*x := h.xpos.trans_le h.xx
  have h₁ := (hy.calm G (Layout.Refines.refl _ _ _) T).mpr (hc.sub (inside.refl s) sdiff_subset)
  have h₂ : (q^3*x)⁻¹*T = q := by
    rw [inv_mul_eq_div,div_eq_iff hb.ne',← h.value]
    ring
  refine ⟨(hy.runs.scale (inv_nonneg.mpr hb.le)).weaken ?_,?_⟩
  · rw [inv_mul_eq_div,div_le_iff₀ hb,mul_comm m (q^3*x)]
    exact h.floor he (Nat.cast_nonneg _)
  simpa only [h₂] using h₁.scale (inv_nonneg.mpr hb.le)

theorem unscale (h : Scale n m R T q x) (hx : Runs X G s U A m) (hy : Removal X Y G s U P A s.lo m (q^3*x) (m*x))
    (hl : -(Y.scale (q^3*x)⁻¹).cost s ≤
      q/R^2 * (Y.scale (q^3*x)⁻¹).bill G s (U \ P) A.precision) :
    -X.cost s ≤ 2*(m*x)*G.sum s P + 3*(T/R^2)*X.bill G s (U \ P) A.precision := by
  have hb : 0 < q^3*x := h.xpos.trans_le h.xx
  rw [Track.cost_scale,← mul_neg,inv_mul_eq_div,div_le_iff₀ hb] at hl
  have h₁ := mul_le_mul_of_nonneg_left
    (show (Y.scale (q^3*x)⁻¹).bill G s (U \ P) A.precision ≤ X.bill G s (U \ P) A.precision
      from add_le_add (hy.load _) le_rfl)
    (div_nonneg h.qpos.le (sq_nonneg R))
  have h₂ := hl.trans (mul_le_mul_of_nonneg_right h₁ hb.le)
  have h₃ : -Y.cost s ≤ T/R^2*X.bill G s (U \ P) A.precision := by
    rw [← h.value]
    exact h₂.trans_eq (by ring)
  have h₄ := mul_le_mul h.removed
    (show X.load s A.precision ≤ X.bill G s (U \ P) A.precision from
      le_add_of_nonneg_right (hx.regular.sub (inside.refl s) sdiff_subset).sum_nonneg)
    (hx.load_nonneg _) (mul_nonneg (by norm_num) (div_nonneg h.tpos.le (sq_nonneg R)))
  linarith only [h₃,h₄,hy.first rfl]

end Loss

end VASS.Ordinary.Travel.Pricing
