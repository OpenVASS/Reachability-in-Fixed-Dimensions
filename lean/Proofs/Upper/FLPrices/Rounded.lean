import Proofs.Upper.FLPrices.RecoveryBill
import Proofs.Upper.MovingPrices.Theorem

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Finset Linear Matrix Travel Travel.Pricing
open scoped Classical

variable {d n : ℕ} {I J K O : Type} {X : Pricing.Track d I J K O} {shared : ℕ → Prop}
  {A : Data} {v : O → ℝ} {θ : ℝ} {t : ℕ}

variable [Fintype O]

noncomputable def roundTrack (X : Pricing.Track d I J K O) (q : Fin n → O → ℝ) :
    Pricing.Track d I J K O := fun t =>
  if ht : t < n then (X t).move (q ⟨t,ht⟩ - (X t).price) else X t

theorem roundTrack_at (q : Fin n → O → ℝ) (ht : t < n) :
    roundTrack X q t = (X t).move (q ⟨t,ht⟩ - (X t).price) := dif_pos ht

@[simp] theorem roundTrack_input (q : Fin n → O → ℝ) (t : ℕ) :
    (roundTrack X q t).input = (X t).input := by unfold roundTrack; split <;> rfl

@[simp] theorem roundTrack_output (q : Fin n → O → ℝ) (t : ℕ) :
    (roundTrack X q t).output = (X t).output := by unfold roundTrack; split <;> rfl

theorem roundTrack_price (q : Fin n → O → ℝ) (ht : t < n) (i : O) :
    (roundTrack X q t).price i = q ⟨t,ht⟩ i := by
  rw [roundTrack_at q ht]
  change (X t).price i + (q ⟨t,ht⟩ i - (X t).price i) = _
  ring

variable [Fintype I]

theorem round_recoverable {b : ℝ} (hn : 0 < n) (hwidth : Fintype.card O < A.width)
    (hvalid : ∀ t < n, (X t).Valid A b)
    (hmatch : ∀ t, t+1 < n → shared t → (X t).output = (X (t+1)).input)
    (hv : 0 ≤ v) (hleft : ∀ t < n, (X t).input ≤ v) (hright : ∀ t < n, (X t).output ≤ v)
    (hθ : 0 ≤ θ) (hbudget : b+(A.expense:ℝ)*θ ≤ 1)
    (q : Fin n → O → ℝ) (hq : Monotone q)
    (herr : ∀ t : Fin n, ∀ i, |q t i - (X t).price i| ≤ θ) :
    Recoverable (roundTrack X q) n shared A v := by
  refine ⟨hn, hwidth, ?_, ?_, ?_, hv, ?_, ?_⟩
  · intro t ht
    rw [roundTrack_at q ht]
    exact ((hvalid t ht).move hθ (herr ⟨t,ht⟩)).weaken hbudget
  · intro t ht i
    rw [roundTrack_price q (by omega : t < n), roundTrack_price q ht]
    exact hq (show (⟨t, by omega⟩ : Fin n) ≤ ⟨t+1, ht⟩ from Nat.le_succ t) i
  · exact fun t ht hs => by simpa using hmatch t ht hs
  · exact fun t ht => by simpa using hleft t ht
  · exact fun t ht => by simpa using hright t ht

variable [Fintype K] {Ω : Type} [Fintype Ω]

@[simp] theorem roundTrack_load (q : Fin n → O → ℝ) (t E : ℕ) :
    (roundTrack X q t).load E = (X t).load E := by unfold roundTrack; split <;> rfl

omit [Fintype I] [Fintype K] in
@[simp] theorem roundTrack_endpoints (q : Fin n → O → ℝ) :
    endpointFee (roundTrack X q) n shared = endpointFee X n shared := by
  simp [endpointFee]

theorem average_round_cost (q : Ω → Fin n → O → ℝ) (w : Ω → ℝ)
    (hone : ∑ ω, w ω = 1) (hmeans : ∀ t : Fin n, ∀ i, ∑ ω, w ω*q ω t i = (X t).price i) :
    (∑ ω, w ω*((recover (roundTrack X (q ω)) n shared).cost (recoverySpan n))) =
      ∑ t ∈ range n, (X t).cost := by
  simp_rw [recovery_cost, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  have ht' := mem_range.mp ht
  simp_rw [roundTrack_at _ ht', Moment.cost_move, mul_add, sum_add_distrib,
    ← sum_mul, hone, one_mul, add_eq_left]
  simp only [dotProduct, Pi.sub_apply, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  calc
    _ = (∑ ω, w ω * (q ω ⟨t,ht'⟩ i - (X t).price i)) * (X t).change i := by
      rw [sum_mul]
      refine sum_congr rfl fun ω _ => ?_
      ring
    _ = 0 := by
      simp_rw [mul_sub, sum_sub_distrib]
      rw [hmeans, ← sum_mul, hone, one_mul, sub_self, zero_mul]

noncomputable def jumpPotential (X : Pricing.Track d I J K O) (n : ℕ) (shared : ℕ → Prop) :=
  ∑ t ∈ range (n-1), if shared t then
    ∑ i, ((X (t+1)).price i - (X t).price i) * (X t).output i else 0

omit [Fintype I] [Fintype K] in
theorem average_jump_fee (q : Ω → Fin n → O → ℝ) (w : Ω → ℝ)
    (hnonneg : ∀ t < n, 0 ≤ (X t).output)
    (hjumps : ∀ t u : Fin n, t ≤ u → ∀ i,
      (∑ ω, w ω*(if q ω t i < q ω u i then θ else 0)) ≤ (X u).price i - (X t).price i) :
    θ*(∑ ω, w ω*jumpFee (roundTrack X (q ω)) n shared) ≤ jumpPotential X n shared := by
  unfold jumpFee jumpPotential
  simp only [roundTrack_output]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun t ht => ?_
  have ht₁ : t+1 < n := by have := mem_range.mp ht; omega
  have ht₀ : t < n := by omega
  by_cases hs : shared t
  · simp_rw [if_pos hs, roundTrack_price _ ht₀, roundTrack_price _ ht₁, mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    have h := mul_le_mul_of_nonneg_right
      (hjumps ⟨t,ht₀⟩ ⟨t+1,ht₁⟩ (Nat.le_succ t) i) (hnonneg t ht₀ i)
    refine le_trans ?_ h
    rw [sum_mul]
    refine sum_le_sum fun ω _ => ?_
    by_cases he : q ω ⟨t,ht₀⟩ i < q ω ⟨t+1,ht₁⟩ i
    · simp only [if_pos he]
      exact le_of_eq (by ring)
    · simp [he]
  · simp [hs]

end VASS.Ordinary.Raw.Terminal.Redemption.FL
