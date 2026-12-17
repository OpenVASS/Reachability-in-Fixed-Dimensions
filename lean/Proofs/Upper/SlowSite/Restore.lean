import Proofs.Upper.SlowSite.Transfer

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

variable [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]

omit [Fintype K] [DecidableEq O] in
theorem Runs.width_bound (hx : Runs X G s U A b) (h : Limits A m C) :
    1+2*(U.card:ℝ) ≤ m := (show 1+2*(U.card:ℝ) ≤ 1+2*(A.width:ℝ) by
  have h' : (U.card:ℝ) ≤ A.width := Nat.cast_le.mpr hx.card.le
  linarith only [h']).trans h.width

omit [Fintype O] [DecidableEq O] in
theorem Track.net_roots (X : Track d I J K O) (hg : s.good) (hp : P ⊆ G.roots s U)
    (hp' : P ⊆ H.roots s U) : X.net H s P = X.net G s P := by
  refine sum_congr rfl fun i hi => ?_
  rw [hg.parts_single (Layout.mem_roots.mp (hp hi)).2,
    hg.parts_single (Layout.mem_roots.mp (hp' hi)).2]

theorem Removal.restore (hy : Removal X Y G s U P A t b δ x)
    (h : Limits A m C) (hl : Through d I J K O A C (U \ P).card)
    (hx : Runs X G s U A b) (hn : G.Nested s U) (hp : P ⊆ G.roots s U)
    (hd : 0 < δ) (he : δ ≤ x) (hs : x ≤ C^2*δ) (hb : b ≤ x)
    (hc : G.calm s P X.rate δ)
    (hf : Y.bill G s (U \ P) A.precision ≤ f) (he' : |X.cost s - Y.cost s| ≤ 4*x*f) :
    -X.cost s ≤ C^3*x*f ∧
    ∃ H, Division X G H s U δ ∧ H.Nested s U ∧ P ⊆ H.roots s U ∧
      H.sum s P = G.sum s P ∧ H.sum s (U \ P) ≤ C^8 * (f + max (X.cost s) 0/x) := by
  have hx' := hd.trans_le he
  have hC := h.pos
  have hw : 0 ≤ f := (hy.runs.bill_nonneg _).trans hf
  have hb' : b + A.expense * (δ + x) ≤ C*x := by
    linarith only [hb,hx',mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) A.expense),
      mul_le_mul_of_nonneg_right (h.expense.trans h.room) hx'.le]
  obtain ⟨h₁,H,hh,h₂⟩ := hl.scaled le_rfl hC hy.runs (hn.sub (inside.refl s) sdiff_subset)
    hb' (by positivity)
  obtain ⟨h₃,h₄⟩ := h.slow_bounds hx' hw hf he' h₁
  obtain ⟨H',hh',hn',hp',hs',hb''⟩ :=
    site_division X G s U P A b (C*x) δ hx hp hc (by positivity) hd H (hy.transfer hh)
  refine ⟨h₃,H',hh',hn',hp',hs',hb''.trans ?_⟩
  exact (mul_le_mul (h.slow_factor hd hs (hx.width_bound h) hx'.le) (h₂.trans h₄)
    hh.regular.sum_nonneg (by positivity)).trans_eq (by ring)

theorem Limits.restore_bill (h : Limits A m C) (hf : 0 ≤ f) (hx : 0 < x)
    (he : a₀ ≤ f+a₁) (hs : a₁ ≤ C^8*(f+max g 0/x)) :
    a₀ ≤ C^10*(f+max g 0/x) := by
  have h₀ := add_nonneg hf (div_nonneg (le_max_right g 0) hx.le)
  have h₁ := mul_le_mul_of_nonneg_right (h.add_pow (by decide : 0 < 10) (by decide : 8 < 10)) h₀
  linarith only [he,hs,h₁,div_nonneg (le_max_right g 0) hx.le]

end VASS.Ordinary.Travel.Pricing
