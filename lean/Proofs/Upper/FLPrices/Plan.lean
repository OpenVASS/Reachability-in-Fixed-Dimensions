import Statements.PricePlan
import Proofs.Upper.PriceRounds.Stage

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Finset Travel Travel.Pricing

variable {d dQuery L C E : ℕ} {J K : Type} [Fintype J] [Fintype K]

theorem plan_prices (hh : ArbitraryHigh)
    (hp : PricePlan dQuery dQuery d (Fintype.card J) L C)
    (he : 1 ≤ E) (M : ℕ)
    (Y : Pricing.Track dQuery (Fin d) J K (Fin d)) (G : Layout (Fin d)) (s : Span)
    (hy : Runs Y G s univ (Data.initial dQuery d L C E M) 1) (hn : G.Nested s univ) :
    max (-Y.cost s) 0 ≤ (C:ℝ)^4*Y.bill G s univ E ∧
    ∃ H, Division Y G H s univ 1 ∧ H.sum s univ ≤
      (C:ℝ)^4*(Y.bill G s univ E+max (Y.cost s) 0) := by
  obtain ⟨_,m,_,_,hj,_,hr⟩ := hp
  have htake : Joint.rounds (d+1) ≤ Common.rounds (d+1) := by
    unfold Common.rounds
    exact Nat.le_add_right _ _
  have hrd := (hr E he M).take htake
  have hcard : Rounds dQuery (Fintype.card (Fin d)) (Fintype.card J) m (Joint.rounds (d+1))
      (Data.initial dQuery d L C E M) := by simpa only [Fintype.card_fin] using hrd
  obtain ⟨hneg,H,hdiv,hsum⟩ := (hh Y G s univ _ m hcard hn).1 hy
  have hcoef : (Joint.bound m (d+1))^4 ≤ (C:ℝ)^4 := by
    have hz : 0 ≤ Joint.bound m (d+1) := by unfold Joint.bound Joint.coeff; positivity
    exact pow_le_pow_left₀ hz hj _
  have hf := hy.bill_nonneg E
  exact ⟨hneg.trans (mul_le_mul_of_nonneg_right hcoef hf), H, hdiv,
    hsum.trans (mul_le_mul_of_nonneg_right hcoef (add_nonneg hf (le_max_right _ _)))⟩

end VASS.Ordinary.Raw.Terminal.Redemption.FL
