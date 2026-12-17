import Proofs.Upper.GeneralStart.Interior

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

theorem Limits.step_ratio (h : Limits A m C) (hx : C^2 ≤ x) :
    1 ≤ x/C^2 ∧ x/C^2 ≤ x ∧ x ≤ C^2*(x/C^2) ∧ m*(x/C^2) ≤ x/2 := by
  have hc := h.pos
  have hx' := (sq_nonneg C).trans hx
  have hq : 2*m ≤ C^2 := by linarith only [h.room,h.twice (by decide : 1 < 2)]
  have he := mul_div_cancel₀ x (by positivity : C^2 ≠ 0)
  refine ⟨(le_div_iff₀ (by positivity)).mpr (by simpa using hx),
    div_le_self hx' (one_le_pow₀ h.one),he.ge,?_⟩
  linarith only [he,mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ x/C^2)]

theorem Margin.adjust (h : Margin A m C B L₀) (hf : 0 ≤ f) (he : C^2 ≤ x)
    (hb : w ≤ L₀^12*(L₀^12*f+max g 0/x)) :
    L₀ * ((2+x/(x/C^2))*w) ≤ L₀^27*(f+max g 0) := by
  have hc := h.pos
  have hL := h.lpos
  have hg := le_max_right g 0
  have hx := (one_le_pow₀ h.one).trans he
  have hx' := zero_lt_one.trans_le hx
  have hz : 2+x/(x/C^2) ≤ L₀^2 := by
    rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ hx'.ne']
    nlinarith only [h.cpower (by decide : 2 ≤ 128),h.base.trans h.c_le]
  have hb' : w ≤ L₀^12*(L₀^12*(f+max g 0)) := by
    rw [mul_add (L₀^12) f]
    exact hb.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ((div_le_self hg hx).trans
        (le_mul_of_one_le_left hg (one_le_pow₀ h.lone)))) (by positivity))
  calc
    _ ≤ L₀ * ((2+x/(x/C^2)) * (L₀^12*(L₀^12*(f+max g 0)))) := by gcongr
    _ ≤ L₀ * (L₀^2 * (L₀^12*(L₀^12*(f+max g 0)))) := by gcongr
    _ = _ := by ring

variable [Fintype I] [Fintype K] [Fintype O]

theorem Margin.refine (h : Margin A m C B L₀) (hx : Runs X G s U A 1)
    (he : C^2 ≤ x) (hh : Division X G H s U x)
    (hb : H.sum s U ≤ L₀^12*(L₀^12*X.bill G s U A.precision + max (X.cost s) 0/x)) :
    ∃ H', Division X G H' s U (x/C^2) ∧ H'.Nested s U ∧
      X.bill H' s U A.precision ≤ L₀^32 * (X.bill G s U A.precision + max (X.cost s) 0) := by
  have hd := zero_lt_one.trans_le (h.step_ratio he).1
  obtain ⟨H',hh',hb'⟩ := hh.tighten hx.toFollows Subset.rfl hd
  refine ⟨_,hh'.nest,hh'.regular.nest_ordered.nested,?_⟩
  have hw := ((hx.width_bound h.toLimits).trans h.room).trans h.c_le
  have hc := h.adjust (hx.bill_nonneg _) he hb
  have hs := (hh'.regular.nest_sum hx.good).trans
    ((mul_le_mul hw hb' hh'.regular.sum_nonneg h.lpos.le).trans hc)
  have hf := hx.bill_nonneg A.precision
  have hg := le_max_right (X.cost s) 0
  have h₁ := mul_le_mul_of_nonneg_right ((h.toLimits.weaken h.c_le).add_pow
    (by decide : 0 < 32) (by decide : 27 < 32)) (add_nonneg hf hg)
  have h₂ : X.load s A.precision ≤ X.bill G s U A.precision :=
    le_add_of_nonneg_right hx.regular.sum_nonneg
  rw [Track.bill]
  linarith only [h₁,h₂,hs,hg]

end VASS.Ordinary.Travel.Pricing
