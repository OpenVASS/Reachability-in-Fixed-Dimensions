import Proofs.Upper.FLPrices.Theorem
import Proofs.Upper.FLRounding.Theorem

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Finset Travel Travel.Pricing

variable {d n : ℕ} {I J K O : Type} [Fintype I] [Fintype K] [Fintype O]
  {X : Pricing.Track d I J K O} {shared : ℕ → Prop} {A : Data} {v : O → ℝ}
  {b θ C F J₀ G₀ : ℝ} {S : Finset ℕ} {R : Finset O} {wherePeak : ℕ → ℕ}

/-- Apply the FL bound after preparing the data for the unit-floor price theorem. -/
theorem prepared_peaks (hn : 0 < n) (hwidth : Fintype.card O < A.width)
    (hvalid : ∀ t < n, (X t).Valid A b)
    (hmatch : ∀ t, t+1 < n → shared t → (X t).output = (X (t+1)).input)
    (hv : 0 ≤ v) (hleft : ∀ t < n, (X t).input ≤ v) (hright : ∀ t < n, (X t).output ≤ v)
    (hmono : Monotone (fun t : Fin n => (X t).price))
    (hθ : 0 < θ) (hmesh : θ ≤ 1) (hbudget : b+(A.expense:ℝ)*θ ≤ 1) (hC : 0 ≤ C)
    (hFixed : (∑ t ∈ range n, (X t).load A.precision) + endpointFee X n shared + (∑ i, v i) ≤ F)
    (hJump : jumpPotential X n shared ≤ θ*J₀) (hCost : (∑ t ∈ range n, (X t).cost) ≤ G₀)
    (hTime : ∀ a ∈ S, wherePeak a < n)
    (hSep : ∀ i ∈ R, ∀ a ∈ S, ∀ b ∈ S, a+3 ≤ b →
      4 ≤ (X (wherePeak b)).price i - (X (wherePeak a)).price i)
    (hPrices : ∀ Y : Pricing.Track d I J K O, ∀ G : Layout O, ∀ s : Span,
      Runs Y G s univ A 1 → G.Nested s univ →
      max (-Y.cost s) 0 ≤ C*Y.bill G s univ A.precision ∧
      ∃ H, Division Y G H s univ 1 ∧ H.sum s univ ≤
        C*(Y.bill G s univ A.precision+max (Y.cost s) 0)) :
    (∑ a ∈ S, ∑ i ∈ R, (X (wherePeak a)).input i) ≤ 3*C*((1+C)*(F+2*J₀)+G₀) := by
  obtain ⟨Ω,inst,w,q,hw₀,hw₁,hOrder,hErr,hMeans,hJumps⟩ :=
    rounding O (fun t => (X t).price) hmono θ hθ
  letI := inst
  have hRec (ω : Ω) : Recoverable (roundTrack X (q ω)) n shared A v :=
    round_recoverable hn hwidth hvalid hmatch hv hleft hright hθ.le hbudget (q ω) (hOrder ω) (hErr ω)
  exact peaks_from_prices q w hRec hθ hmesh hw₀ hw₁ hC hErr hMeans hJumps
    (fun t ht => (hvalid t ht).right) hFixed hJump hCost hTime hSep hPrices

end VASS.Ordinary.Raw.Terminal.Redemption.FL
