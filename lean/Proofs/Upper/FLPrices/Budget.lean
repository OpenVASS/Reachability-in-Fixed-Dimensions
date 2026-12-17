import Proofs.Upper.FLPrices.Rounded

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Finset Travel Travel.Pricing
open scoped Classical

variable {d n : ℕ} {I J K O : Type} [Fintype O]
  {X : Pricing.Track d I J K O} {shared : ℕ → Prop}

/-- The unscaled dual stock charge pays for all shared links of the
rescaled plan. Independent interval endpoints are charged separately. -/
theorem jump_potential_le {s Γ : ℝ} (hs : 0 < s) (stock rise : ℕ → O → ℝ)
    (hStock : ∀ t i, 0 ≤ stock t i) (hRise : ∀ t i, 0 ≤ rise t i)
    (hScaled : ∀ t ∈ range (n-1), shared t → ∀ i, (X t).output i ≤ stock t i/s)
    (hRetain : ∀ t ∈ range (n-1), shared t → ∀ i,
      (X (t+1)).price i - (X t).price i ≤ rise t i)
    (hNonneg : ∀ t ∈ range (n-1), ∀ i, 0 ≤ (X t).output i)
    (hOld : (∑ t ∈ range (n-1), ∑ i, rise t i * stock t i) ≤ Γ) :
    jumpPotential X n shared ≤ Γ/s := by
  unfold jumpPotential
  refine le_trans ?_ (div_le_div_of_nonneg_right hOld hs.le)
  rw [div_eq_mul_inv, sum_mul]
  refine sum_le_sum fun t ht => ?_
  by_cases h : shared t
  · rw [if_pos h, sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [← div_eq_mul_inv, mul_div_assoc]
    exact (mul_le_mul_of_nonneg_right (hRetain t ht h i) (hNonneg t ht i)).trans
      (mul_le_mul_of_nonneg_left (hScaled t ht h i) (hRise t i))
  · rw [if_neg h, ← div_eq_mul_inv]
    apply div_nonneg _ hs.le
    exact sum_nonneg fun i _ => mul_nonneg (hRise t i) (hStock t i)

theorem peaks_with_uniform_budget {P C F J₀ G₀ X₀ E : ℝ}
    {f j g : ℝ} (hC : 0 ≤ C) (hj₀ : 0 ≤ j) (hg₀ : 0 ≤ g)
    (hX : 0 ≤ X₀) (hE : 0 ≤ E)
    (hPeak : P ≤ 3*C*((1+C)*(F+2*J₀)+G₀))
    (hf : F ≤ f*(1+X₀+E)) (hj : J₀ ≤ j) (hg : G₀ ≤ g) :
    P ≤ (3*C*((1+C)*(f+2*j)+g))*(1+X₀+E) := by
  have hsum : 1 ≤ 1+X₀+E := by linarith
  have hj' := hj.trans (by simpa using mul_le_mul_of_nonneg_left hsum hj₀)
  have hg' := hg.trans (by simpa using mul_le_mul_of_nonneg_left hsum hg₀)
  have hc₁ : 0 ≤ 1+C := by linarith
  have hu := add_le_add hf (mul_le_mul_of_nonneg_left hj' (by norm_num : (0:ℝ) ≤ 2))
  have hv := add_le_add (mul_le_mul_of_nonneg_left hu hc₁) hg'
  refine hPeak.trans ((mul_le_mul_of_nonneg_left hv (mul_nonneg (by norm_num) hC)).trans_eq ?_)
  ring

end VASS.Ordinary.Raw.Terminal.Redemption.FL
