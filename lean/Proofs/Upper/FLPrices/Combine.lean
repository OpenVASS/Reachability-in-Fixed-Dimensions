import Proofs.Upper.FLPrices.Average
import Proofs.Upper.FLPrices.Peaks

/-! FL §3.2. Apply both parts of C.3 with the same coefficient and
take a finite weighted average of the resulting estimates. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Finset Travel Travel.Pricing
open scoped Classical

variable {d : ℕ} {I J K O Ω : Type}
  [Fintype I] [Fintype K] [Fintype O] [Fintype Ω]
  {A : Data} {C F L P : ℝ} {S : Finset ℕ} {R : Finset O} {t : ℕ → ℕ}

theorem c3_average_peaks (Y : Ω → Pricing.Track d I J K O) (w : Ω → ℝ)
    (G : Layout O) (s : Span) (hNested : G.Nested s univ)
    (hRuns : ∀ ω, Runs (Y ω) G s univ A 1)
    (hPrices : ∀ X : Pricing.Track d I J K O, ∀ G : Layout O, ∀ s : Span,
      Runs X G s univ A 1 → G.Nested s univ →
      max (-X.cost s) 0 ≤ C*X.bill G s univ A.precision ∧
      ∃ H, Division X G H s univ 1 ∧ H.sum s univ ≤
        C*(X.bill G s univ A.precision+max (X.cost s) 0))
    (hw : 0 ≤ w) (hone : ∑ ω, w ω = 1) (hC : 0 ≤ C)
    (hBill : (∑ ω, w ω*(Y ω).bill G s univ A.precision) ≤ F)
    (hCost : (∑ ω, w ω*(Y ω).cost s) ≤ L)
    (hTime : ∀ a ∈ S, t a ∈ s.times)
    (hPeaks : ∀ ω, P = ∑ a ∈ S, ∑ i ∈ R, (Y ω (t a)).input i)
    (hGap : ∀ ω, ∀ i ∈ R, ∀ a ∈ S, ∀ b ∈ S, a+3 ≤ b →
      1 < (Y ω).rate i (t b) - (Y ω).rate i (t a)) :
    P ≤ 3*C*((1+C)*F+L) := by
  have hc3 (ω : Ω) := hPrices (Y ω) G s (hRuns ω) hNested
  refine average_charge hw hone hC (fun ω => (hc3 ω).1) (fun ω => ?_) hBill hCost
  obtain ⟨H,hD,hMax⟩ := (hc3 ω).2
  rw [hPeaks ω]
  exact (separated_peaks hD (subset_univ R) hTime (hGap ω)).trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hMax (by norm_num : (0 : ℝ) ≤ 3))

end VASS.Ordinary.Raw.Terminal.Redemption.FL
