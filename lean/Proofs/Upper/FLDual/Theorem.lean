import Proofs.Upper.FLDual.One
import Proofs.Upper.FLDual.Combine

/-! Normalize each certificate to four units of price increase on its
failed interval. Summation keeps the old-plan charge proportional to the
number of requests, independently of the lengths of the words. -/
namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Matrix VASS.Linear.Timeline

theorem forced_low_prices : ForcedLowPrices := by
  intro n I J K Q _ _ _ _ P v x R S b hp he hS hf
  choose z m a B hB hprice hcuts using fun q => one_separator hp he (hS q) (hf q)
  let c (q : Q) : ℝ := 4 / B q
  have hc (q : Q) : 0 ≤ c q := div_nonneg (by norm_num) (hB q).le
  have h4 (q : Q) : c q * B q = 4 := by
    unfold c
    exact div_mul_cancel₀ _ (hB q).ne'
  have hs (q : Q) : Prices P v x (c q • z q) (c q • m q) (c q • a q) (4*b) := by
    have h := (hprice q).scale (hc q)
    rwa [← mul_assoc,h4] at h
  have h := Prices.add_family hs
  have hb : (∑ _q : Q, 4*b) = 4 * Fintype.card Q * b := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  rw [hb] at h
  refine ⟨_,_,_,h,fun q i hi => ?_⟩
  calc
    4 = c q * B q := (h4 q).symm
    _ ≤ c q * ∑ t ∈ S q, m q t i := mul_le_mul_of_nonneg_left (hcuts q i hi) (hc q)
    _ = ∑ t ∈ S q, c q * m q t i := by rw [Finset.mul_sum]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro t _
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      exact Finset.single_le_sum (fun j _ => mul_nonneg (hc j) ((hprice j).cuts t i)) (Finset.mem_univ q)

end VASS.Ordinary.Raw.Terminal.Redemption.FL
