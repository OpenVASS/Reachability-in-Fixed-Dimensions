import Proofs.Upper.PriceControl.Budget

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
    {pick : ℕ → Span} {D₀ : Span → Layout O} {α β : ℝ}

variable [Fintype I] [Fintype K] [Fintype O]

theorem Control.unscale (h : Control (X.scale b⁻¹) G s U E C) (hc : 0 < C) (hb : 0 < b) :
    -X.cost s ≤ b*C*X.bill G s U E ∧
    ∃ H, Division X G H s U b ∧ H.sum s U ≤ C*(C*X.bill G s U E + max (X.cost s) 0/b) := by
  have he := h.loss hc
  rw [Track.cost_scale,← mul_neg,inv_mul_eq_div,div_le_iff₀ hb] at he
  refine ⟨he.trans_eq (by change C*X.bill G s U E*b = _; ring),?_⟩
  obtain ⟨H,hh,hs⟩ := h.subdivision hc.le
  rw [Track.cost_scale,inv_mul_eq_div] at hs
  have hm : max (X.cost s/b) 0 ≤ max (X.cost s) 0/b :=
    max_le (div_le_div_of_nonneg_right (le_max_left _ _) hb.le) (div_nonneg (le_max_right _ _) hb.le)
  exact ⟨H,hh.unscale (inv_pos.mpr hb) (inv_mul_cancel₀ hb.ne').ge,
    hs.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hm) hc.le)⟩

theorem Control.of_bounds (hx : Runs X G s U A b) (hc : 0 < C) (hc' : C + 1 ≤ B)
    (hl : -X.cost s ≤ C*X.bill G s U E)
    (he : ∃ H, Division X G H s U 1 ∧ H.sum s U ≤ C*(X.bill G s U E+max (X.cost s) 0)) :
    Control X G s U E B := by
  have h : Budget X G s U E B C :=
    Budget.make (hx.bill_nonneg _) hc.le hl hc' hc.le (by simpa only [one_mul] using he)
  exact h.weak (hx.bill_nonneg _) hc le_rfl (le_trans (le_add_of_nonneg_right zero_le_one) hc')

theorem price_control : PriceControl := by
  intro d I J K O _ _ _ _ X G s U A b C _ hc
  exact ⟨fun _ hd hb he => Control.paste hd hb he,fun h => ⟨h.loss hc,h.subdivision hc.le⟩⟩

end VASS.Ordinary.Travel.Pricing
