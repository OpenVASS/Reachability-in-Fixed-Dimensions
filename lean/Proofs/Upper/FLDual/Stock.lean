import Proofs.Upper.FLDual.Combine

/-! Read a price increase as the sum of its intervening cut multipliers.
On internal cuts the corresponding term in the charge is physical stock. -/
namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Matrix VASS.Linear.Timeline

variable {n : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {P : Job n I J} {v : K → VASS.Linear.Timeline.Step n I J} {x : K → ℝ}
    {z : I → ℝ} {m : Fin (n+1) → I → ℝ} {a : J → ℝ} {b : ℝ}

omit [Fintype I] [Fintype J] [Fintype K] in
theorem stockPrice_interval (z : I → ℝ) (m : Fin (n+1) → I → ℝ) (i : I)
    {s t : ℕ} (h : s ≤ t) :
    stockPrice z m t i - stockPrice z m s i =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n+1) => s < k.val ∧ k.val ≤ t), m k i := by
  change (z i - price m t i) - (z i - price m s i) = _
  rw [show (z i - price m t i) - (z i - price m s i) = price m s i - price m t i by ring]
  simp only [price,← Finset.sum_sub_distrib,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h₁ : s < k.val
  · by_cases h₂ : t < k.val
    · simp [h₁,h₂,not_le_of_gt h₂]
    simp [h₁,h₂,le_of_not_gt h₂]
  have h₂ : ¬ t < k.val := fun ht => h₁ (h.trans_lt ht)
  simp [h₁,h₂]

omit [Fintype J] in
theorem stockGap_exact (he : P.stock v x n = P.request) :
    stockGap P v x m = ∑ h ∈ Finset.univ.filter (fun h : Fin (n+1) => h.val < n),
      m h ⬝ᵥ P.stock v x h := by
  simp only [stockGap,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro h _
  by_cases h' : h.val < n
  · simp [h',Job.need,ne_of_lt h']
  have hh : h.val = n := by have := h.isLt; omega
  simp [hh,Job.need,he]

theorem Prices.internal_charge (h : Prices P v x z m a b) (hp : Plan P v x)
    (he : P.stock v x n = P.request) (S : Finset (Fin (n+1))) (hS : ∀ k ∈ S, k.val < n) :
    (∑ k, x k * pairing z m a (v k)) + (∑ k ∈ S, m k ⬝ᵥ P.stock v x k) ≤ b := by
  have h' := h.charge
  rw [stockGap_exact he] at h'
  apply le_trans _ h'
  apply add_le_add_right
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k hk _ => ?_)
  · simpa using hS k hk
  have hk' : k.val < n := (Finset.mem_filter.mp hk).2
  apply dotProduct_nonneg_of_nonneg (h.cuts k)
  intro i
  simpa [Job.need,ne_of_lt hk'] using hp.paid k hk'.le i

end VASS.Ordinary.Raw.Terminal.Redemption.FL
