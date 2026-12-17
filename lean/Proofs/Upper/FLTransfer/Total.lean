import Proofs.Upper.FLTransfer.Redistribute

/-! FL §3.1. Collect the pairing discrepancy by removed stock site. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Finset
open scoped Classical

theorem removedPrices_total {d : ℕ} {R D T : Finset (Fin d)} {a : Fin d → Fin d → ℝ}
    {p : ℕ → Fin d → ℝ} {p₀ : Fin d → ℝ} (S : ℕ → Fin d → ℝ)
    (W : ℕ → ℝ) (n : ℕ) (ht : D ⊆ T) :
    let v := fun t i => S (t+1) i - S t i
    (∀ t ∈ range n, ∀ j ∈ T, v t j = ∑ i ∈ R, a j i * v t i) →
    (∑ t ∈ range n, W t * (∑ i, removedPrices R D T a p p₀ t i * v t i)) =
      (∑ t ∈ range n, W t * (∑ i ∈ T, p t i * v t i)) -
        ∑ j ∈ T \ D, ∑ t ∈ range n, W t * ((p t j - p₀ j) * v t j) := by
  intro v hrecover
  calc
    _ = ∑ t ∈ range n, (W t * (∑ i ∈ T, p t i * v t i) -
        ∑ j ∈ T \ D, W t * ((p t j - p₀ j) * v t j)) := by
      apply sum_congr rfl
      intro t ht'
      rw [removedPrices_pairing ht (hrecover t ht'), mul_sub, mul_sum (s := T \ D)]
    _ = _ := by rw [sum_sub_distrib, sum_comm (s := range n) (t := T \ D)]

end VASS.Ordinary.Raw.Terminal.Redemption.FL
