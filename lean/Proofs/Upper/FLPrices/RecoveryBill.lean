import Proofs.Upper.FLPrices.Recover

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Finset Linear Matrix Travel Travel.Pricing Span
open scoped Classical

variable {d n : ℕ} {I J K O : Type} {X : Pricing.Track d I J K O} {shared : ℕ → Prop}
  {A : Data} {v : O → ℝ}

private theorem sum_three {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    (∑ t ∈ range (3*n), f t) = ∑ t ∈ range n, (f (3*t) + f (3*t+1) + f (3*t+2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 3*(n+1) = ((3*n+1)+1)+1 by omega, sum_range_succ, sum_range_succ,
      sum_range_succ, sum_range_succ, ih]
    ac_rfl

variable [Fintype I] [Fintype K] [Fintype O]

omit [Fintype O] in
theorem empty_cost (x : Moment d I J K O) (a b : O → ℝ) :
    (emptyMoment x a b).cost = 0 := by simp [Moment.cost, emptyMoment]

theorem empty_load (x : Moment d I J K O) (a b : O → ℝ) (E : ℕ) :
    (emptyMoment x a b).load E = ∑ i, |b i - a i| := by
  simp [Moment.load, Moment.fault, Moment.change, Moment.wear, emptyMoment, flow]

omit [Fintype O] in
theorem recovery_cost :
    (recover X n shared).cost (recoverySpan n) = ∑ t ∈ range n, (X t).cost := by
  change (∑ t ∈ Ico 0 (3*n), ((recover X n shared) t).cost) = _
  rw [Nat.Ico_zero_eq_range, sum_three]
  simp only [recover_before, recover_actual, recover_after, empty_cost, zero_add, add_zero]

noncomputable def entryFee (X : Pricing.Track d I J K O) (n : ℕ) (shared : ℕ → Prop)
    (t : ℕ) := ∑ i, |(X t).input i - priorCarry X n shared t i|

noncomputable def exitFee (X : Pricing.Track d I J K O) (n : ℕ) (shared : ℕ → Prop)
    (t : ℕ) := ∑ i, |carry X n shared t i - (X t).output i|

noncomputable def endpointFee (X : Pricing.Track d I J K O) (n : ℕ) (shared : ℕ → Prop) :=
  (∑ i, (X 0).input i) + (∑ i, (X (n-1)).output i) +
    ∑ t ∈ range (n-1), if shared t then 0 else ∑ i, ((X t).output i + (X (t+1)).input i)

noncomputable def jumpFee (X : Pricing.Track d I J K O) (n : ℕ) (shared : ℕ → Prop) :=
  ∑ t ∈ range (n-1), if shared t then
    ∑ i, if (X t).price i < (X (t+1)).price i then (X t).output i else 0 else 0

namespace Recoverable

omit [Fintype K] in
private theorem neighbor_fee (h : Recoverable X n shared A v) {t : ℕ} (ht : t+1 < n) :
    entryFee X n shared (t+1) + exitFee X n shared t =
      (if shared t then 0 else ∑ i, ((X t).output i + (X (t+1)).input i)) +
        2*(if shared t then
          ∑ i, if (X t).price i < (X (t+1)).price i then (X t).output i else 0 else 0) := by
  unfold entryFee exitFee
  simp only [priorCarry_succ, ← sum_add_distrib]
  by_cases hs : shared t
  · have hm := h.matchStock t ht hs
    rw [if_pos hs, if_pos hs, zero_add, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h₀ := (h.valid t (by omega)).right i
    by_cases he : (X t).price i = (X (t+1)).price i
    · simp [carry, ht, hs, he, ← hm]
    · have hlt := lt_of_le_of_ne (h.monotone t ht i) he
      simp [carry, ht, hs, he, hlt, ← hm, abs_neg, abs_of_nonneg h₀]
      ring
  · rw [if_neg hs, if_neg hs, mul_zero, add_zero]
    refine sum_congr rfl fun i _ => ?_
    have h₀ := (h.valid t (by omega)).right i
    have h₁ := (h.valid (t+1) ht).left i
    simp [carry, hs, abs_neg, abs_of_nonneg h₀, abs_of_nonneg h₁, add_comm]

theorem load_eq (h : Recoverable X n shared A v) (E : ℕ) :
    (recover X n shared).load (recoverySpan n) E =
      (∑ t ∈ range n, (X t).load E) + endpointFee X n shared + 2*jumpFee X n shared := by
  change (∑ t ∈ Ico 0 (3*n), ((recover X n shared) t).load E) = _
  rw [Nat.Ico_zero_eq_range, sum_three]
  simp only [recover_before, recover_actual, recover_after, empty_load, sum_add_distrib]
  change (∑ t ∈ range n, entryFee X n shared t) + (∑ t ∈ range n, (X t).load E) +
    (∑ t ∈ range n, exitFee X n shared t) = _
  have hn : n-1+1 = n := by have := h.nonempty; omega
  have hin := sum_range_succ' (entryFee X n shared) (n-1)
  have hout := sum_range_succ (exitFee X n shared) (n-1)
  rw [hn] at hin hout
  rw [hin, hout]
  have hin₀ : entryFee X n shared 0 = ∑ i, (X 0).input i := by
    exact sum_congr rfl fun i _ => by
      simp [abs_of_nonneg ((h.valid 0 h.nonempty).left i)]
  have hout₀ : exitFee X n shared (n-1) = ∑ i, (X (n-1)).output i := by
    exact sum_congr rfl fun i _ => by
      have h₀ := (h.valid (n-1) (by have := h.nonempty; omega)).right i
      simp [carry, hn, abs_neg, abs_of_nonneg h₀]
  rw [hin₀, hout₀]
  have hb := sum_congr (s₁ := range (n-1)) rfl (fun t ht =>
    h.neighbor_fee (t := t) (by have := mem_range.mp ht; omega))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at hb
  unfold endpointFee jumpFee
  linarith only [hb]

theorem bill_eq (h : Recoverable X n shared A v) (E : ℕ) :
    (recover X n shared).bill (singleLayout v) (recoverySpan n) univ E =
      (∑ t ∈ range n, (X t).load E) + endpointFee X n shared + 2*jumpFee X n shared + ∑ i, v i := by
  rw [Pricing.Track.bill, h.load_eq, single_sum univ h.nonempty]

end Recoverable

end VASS.Ordinary.Raw.Terminal.Redemption.FL
