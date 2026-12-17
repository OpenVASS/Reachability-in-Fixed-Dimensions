import Proofs.Upper.FLPrices.Combine
import Proofs.Upper.FLPrices.Rounded

/-! FL §3.2. The expected external charge counts every chosen endpoint
and at most twice the expected inventory on the jumping sites. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Finset Travel Travel.Pricing
open scoped Classical

variable {d n : ℕ} {I J K O Ω : Type}
  [Fintype I] [Fintype K] [Fintype O] [Fintype Ω]
  {X : Pricing.Track d I J K O} {shared : ℕ → Prop} {A : Data} {v : O → ℝ}
  {θ C F J₀ G₀ : ℝ} {S : Finset ℕ} {R : Finset O} {wherePeak : ℕ → ℕ}

theorem average_recovered_bill (q : Ω → Fin n → O → ℝ) (w : Ω → ℝ)
    (hrec : ∀ ω, Recoverable (roundTrack X (q ω)) n shared A v)
    (hθ : 0 < θ) (hone : ∑ ω, w ω = 1)
    (hnonneg : ∀ t < n, 0 ≤ (X t).output)
    (hjumps : ∀ t u : Fin n, t ≤ u → ∀ i,
      (∑ ω, w ω*(if q ω t i < q ω u i then θ else 0)) ≤ (X u).price i - (X t).price i)
    (hFixed : (∑ t ∈ range n, (X t).load A.precision) + endpointFee X n shared + (∑ i, v i) ≤ F)
    (hJump : jumpPotential X n shared ≤ θ*J₀) :
    (∑ ω, w ω*((recover (roundTrack X (q ω)) n shared).bill (singleLayout v) (recoverySpan n)
      univ A.precision)) ≤ F+2*J₀ := by
  have hj := (average_jump_fee (X := X) (shared := shared) q w hnonneg hjumps).trans hJump
  have h := le_of_mul_le_mul_left hj hθ
  simp_rw [(hrec _).bill_eq, roundTrack_load, roundTrack_endpoints,
    mul_add, sum_add_distrib, ← sum_mul, hone, one_mul]
  have he : (∑ ω, w ω*(2*jumpFee (roundTrack X (q ω)) n shared)) =
      2*(∑ ω, w ω*jumpFee (roundTrack X (q ω)) n shared) := by
    simp_rw [mul_left_comm (w _), ← mul_sum]
  linarith only [h, he, hFixed]

theorem peaks_from_prices (q : Ω → Fin n → O → ℝ) (w : Ω → ℝ)
    (hrec : ∀ ω, Recoverable (roundTrack X (q ω)) n shared A v)
    (hθ : 0 < θ) (hmesh : θ ≤ 1) (hw : 0 ≤ w) (hone : ∑ ω, w ω = 1) (hC : 0 ≤ C)
    (herr : ∀ ω (t : Fin n) i, |q ω t i - (X t).price i| ≤ θ)
    (hmeans : ∀ t : Fin n, ∀ i, (∑ ω, w ω*q ω t i) = (X t).price i)
    (hjumps : ∀ t u : Fin n, t ≤ u → ∀ i,
      (∑ ω, w ω*(if q ω t i < q ω u i then θ else 0)) ≤ (X u).price i - (X t).price i)
    (hnonneg : ∀ t < n, 0 ≤ (X t).output)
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
  let Y := fun ω => recover (roundTrack X (q ω)) n shared
  let s := recoverySpan n
  let G := singleLayout v
  let t (a : ℕ) := 3*(wherePeak a)+1
  have ht : ∀ a ∈ S, t a ∈ s.times := by
    intro a ha
    have ht₀ := hTime a ha
    exact mem_Ico.mpr ⟨Nat.zero_le _, by change t a < 3*n; unfold t; omega⟩
  have hp : ∀ ω, ∀ i ∈ R, ∀ a ∈ S, ∀ b ∈ S, a+3 ≤ b → 1 < (Y ω).rate i (t b) - (Y ω).rate i (t a) := by
    intro ω i hi a ha b hb hgap
    simp only [Y, t, Pricing.Track.rate, recover_actual, roundTrack_price _ (hTime _ hb),
      roundTrack_price _ (hTime _ ha)]
    exact rounding_keeps_separation hmesh (herr _ ⟨_,hTime a ha⟩ i) (herr _ ⟨_,hTime b hb⟩ i)
      (hSep i hi a ha b hb hgap)
  have hE := average_recovered_bill q w hrec hθ hone hnonneg hjumps hFixed hJump
  have hG := (average_round_cost (X := X) (shared := shared) q w hone hmeans).le.trans hCost
  exact c3_average_peaks Y w G s (single_nested s univ) (fun ω => (hrec ω).runs) hPrices
    hw hone hC hE hG ht (fun ω => by simp [Y, t, recover_actual]) hp

end VASS.Ordinary.Raw.Terminal.Redemption.FL
