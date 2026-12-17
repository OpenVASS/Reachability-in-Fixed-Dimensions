import Proofs.Upper.PriceThreshold.Scale

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L D E M p N : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z z' : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O} {G₀ : Layout O} {m R T B q x y w c : ℝ} {Q : Finset Span}
    {C Z L₀ M₀ γ σ : ℝ} {Y₀ : Track d I J K O}

variable [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]

theorem Runs.threshold_error (hx : Runs X G s U A b) (hp : P ⊆ G.roots s U)
    (ht : 0 < T) (ha : X.above s P (-T)) (E : ℕ) :
    |X.cost s - T * (X.retained P T).cost s - (X.lowOut s P T - X.lowIn s P T)| ≤
      T * X.load s E := by
  have h := hx.toFollows.activation hp hx.good ha
  have h₁ := h.cost hx ht.le E
  rw [h.ends hx.toFollows hx.good hp (fun _ _ => X.low_sub ..),
    X.price_part,X.price_part] at h₁
  rw [Track.retained,Track.cost_scale,mul_inv_cancel_left₀ ht.ne']
  exact h₁

theorem Runs.high_cost (hx : Runs X G s U A b) (hn : G.Nested s U) (hp : P ⊆ G.roots s U)
    (hh : HighBelow d I J K O A m C U.card) (hm : 2*(A.expense:ℝ) + 2 ≤ m)
    (hb : b ≤ m) (ht : m ≤ T) (hC : 0 ≤ C) (ha : X.above s P (-T))
    (he : (X.low P T s.last).Nonempty) :
    -(X.retained P T).cost s ≤ C *
      (X.start s (P \ X.low P T s.lo) + X.bill G s (U \ P) A.precision) := by
  have hp' := (X.low_sub P T s.last).trans (hp.trans (G.roots_sub s U))
  have hc : (U \ X.low P T s.last).card < U.card := by
    have := card_sdiff_add_card_eq_card hp'
    have := card_pos.mpr he
    omega
  have h₀ := (expensive_pos hm).trans_le ht
  have h₁ : (X.retained P T).above s (P \ X.low P T s.last) 1 :=
    fun i hi => X.retained_above P s h₀ i (mem_sdiff.mp hi).1
  have h := hh hc (hx.retained hp hm hb ht ha) (hn.sub (inside.refl s) sdiff_subset)
    (low_roots hp _) h₁
  exact h.trans (mul_le_mul_of_nonneg_left (hx.retained_initial hp _ _) hC)

theorem price_threshold : PriceThreshold := by
  intro d I J K O _ _ _ _ X G s U P A b m C T hx hn hp hh hm hb ht hC ha he
  have h₀ := (expensive_pos hm).trans_le ht
  have h₁ := hx.threshold_error hp h₀ ha A.precision
  have h₂ := mul_le_mul_of_nonneg_left (hx.high_cost hn hp hh hm hb ht hC ha he) h₀.le
  have h₃ : X.load s A.precision ≤ X.bill G s (U \ P) A.precision :=
    le_add_of_nonneg_right (hx.regular.sub (inside.refl s) sdiff_subset).sum_nonneg
  linarith only [(abs_le.mp h₁).1,h₂,mul_le_mul_of_nonneg_left h₃ h₀.le]

end VASS.Ordinary.Travel.Pricing
