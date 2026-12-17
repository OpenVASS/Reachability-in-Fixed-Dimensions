import Proofs.Upper.FrozenPrices.First

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L B D E M R p : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z q : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O}

variable [Fintype I] [Fintype K] [Fintype O]

theorem Track.cost_move (X : Track d I J K O) (s : Span) (z : ℕ → O → ℝ) :
    (X.move z).cost s = X.cost s + X.exchange s z := by
  simp [move,cost,exchange,total,Moment.cost_move,sum_add_distrib]

theorem discrepancy_error {m : Moment d I J K O} {w : O → ℝ} (hz : ∀ i, |w i| ≤ δ)
    (hv : ∀ i ∉ V, w i = 0) :
    |w ⬝ᵥ m.output - w ⬝ᵥ m.input - w ⬝ᵥ m.change| ≤ δ * ∑ i ∈ V, m.fault i := by
  rw [← dotProduct_sub,← dotProduct_sub,dotProduct,
    ← sum_subset (subset_univ V) (fun i _ hi => by rw [hv i hi,zero_mul]),mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hz i) (abs_nonneg _)

theorem Follows.discrepancy_error (hx : Follows X G s U) (hm : G.moves s U X z)
    (hz : ∀ t ∈ s.times, ∀ i, |z t i| ≤ δ) (hv : ∀ t ∈ s.times, ∀ i ∉ V, z t i = 0) :
    |X.exchange s z - X.ends G s U z| ≤ δ * X.discrepancy s V := by
  rw [abs_sub_comm,hm.ends_eq hx,Track.exchange,Track.discrepancy,total,total,← sum_sub_distrib]
  simp only [total]
  rw [sum_comm (s:=V),mul_sum]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun t ht =>
    Pricing.discrepancy_error (hz t ht) (hv t ht))

omit [Fintype K] in
theorem Runs.move_fixed (hx : Runs X G s U A b) (hd : 0 ≤ δ) (hz : ∀ t ∈ s.times, ∀ i, |z t i| ≤ δ)
    (he : G.fixed s U (fun t i => (X t).price i + z t i)) :
    Runs (X.move z) G s U A (b+A.expense*δ) := by
  refine ⟨⟨hx.regular,hx.live,?_,hx.left,hx.right⟩,hx.good,hx.width,
    fun t ht => (hx.valid t ht).move hd (hz _ ht)⟩
  intro i hi t ht hq
  have h : (X.move z t).price i = (X.move z (t+1)).price i := he _ hi _ ht hq
  exact ⟨h.le,(hx.joins _ hi _ ht hq).matchStock,fun hn => False.elim (hn h)⟩

theorem Runs.freeze [DecidableEq O] (hx : Runs X G s U A b) (hv : V ⊆ U) (hc : G.calm s U X.rate δ)
    (ho : G.fixed s (U \ V) (fun t => (X t).price)) (hd : 0 ≤ δ) :
    ∃ z, Frozen X G s U V A b δ z := by
  obtain ⟨z,hv',hz,hm,hstart,hn,hf⟩ := hx.toFollows.first hv hc ho hd
  refine ⟨z,hv',hz,hm,hstart,hn,hf,hx.move_fixed hd hz hf,?_⟩
  rw [Track.cost_move]
  have h := le_trans (le_abs_self _) (hx.toFollows.discrepancy_error hm hz hv')
  linarith only [h,hx.ends_nonpos hstart hn]

end VASS.Ordinary.Travel.Pricing
