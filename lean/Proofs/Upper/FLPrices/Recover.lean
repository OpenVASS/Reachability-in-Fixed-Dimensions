import Statements.FLPricesTrack
import Proofs.Upper.PriceIntervals.Charge

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Finset Linear Matrix Travel Travel.Pricing
open scoped Classical

variable {d n : ℕ} {I J K O : Type} {X : Pricing.Track d I J K O} {shared : ℕ → Prop}
  {A : Data} {v : O → ℝ}

theorem recover_before (t : ℕ) :
    recover X n shared (3*t) = emptyMoment (X t) (priorCarry X n shared t) (X t).input := by
  simp [recover, show (3*t)%3 = 0 by omega, show (3*t)/3 = t by omega]

theorem recover_actual (t : ℕ) : recover X n shared (3*t+1) = X t := by
  simp [recover, show (3*t+1)%3 = 1 by omega, show (3*t+1)/3 = t by omega]

theorem recover_after (t : ℕ) :
    recover X n shared (3*t+2) = emptyMoment (X t) (X t).output (carry X n shared t) := by
  simp [recover, show (3*t+2)%3 = 2 by omega, show (3*t+2)/3 = t by omega]

@[simp] theorem priorCarry_zero : priorCarry X n shared 0 = 0 := by simp [priorCarry]

@[simp] theorem priorCarry_succ (t : ℕ) : priorCarry X n shared (t+1) = carry X n shared t := by
  simp [priorCarry]

theorem recover_time {t : ℕ} (ht : t ∈ (recoverySpan n).times) :
    ∃ u < n, t = 3*u ∨ t = 3*u+1 ∨ t = 3*u+2 := by
  have h := (mem_Ico.mp ht).2
  change t < 3*n at h
  exact ⟨t/3, by omega, by omega⟩

theorem recovery_good (hn : 0 < n) : (recoverySpan n).good := by
  change 0 < 3*n
  omega

theorem single_nested (s : Span) (U : Finset O) : (singleLayout v).Nested s U := by
  intro t ht i hi j hj
  exact Or.inl Finset.Subset.rfl

theorem single_regular (s : Span) (U : Finset O) (hv : 0 ≤ v) :
    (singleLayout v).Regular s U := ⟨fun _ _ _ _ _ => rfl, fun i _ _ _ => hv i⟩

theorem single_sum (U : Finset O) (hn : 0 < n) :
    (singleLayout v).sum (recoverySpan n) U = ∑ i ∈ U, v i := by
  apply sum_congr rfl
  intro i hi
  exact (recovery_good hn).fee_one (fun _ _ he => he) (fun _ => v i)

variable [Fintype I] [Fintype O]

theorem empty_valid {x : Moment d I J K O} {a b : O → ℝ} {f : ℝ}
    (h : x.Valid A f) (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : 0 ≤ f) :
    (emptyMoment x a b).Valid A f := by
  refine ⟨h.terms, h.sites, le_rfl, ha, hb, ?_, h.spaces, ?_, ?_, h.counters, h.size⟩
  · intro k
    simp [emptyMoment, Fits]
  · intro k i
    simp [emptyMoment, evaluate, applyInt, dot]
  · intro k
    refine ⟨(h.ready k).1, (h.ready k).2.1, ?_⟩
    intro r _ _ w _
    simp only [reserve, value, emptyMoment, zero_dotProduct, mul_zero, add_zero, zero_add]
    exact mul_nonneg hf (Nat.cast_nonneg _)

namespace Recoverable

theorem carry_nonneg (h : Recoverable X n shared A v) (t : ℕ) :
    0 ≤ carry X n shared t := by
  intro i
  unfold carry
  split
  · next ht => exact (h.valid t (by omega)).right i
  · exact le_rfl

theorem carry_cap (h : Recoverable X n shared A v) (t : ℕ) :
    carry X n shared t ≤ v := by
  intro i
  unfold carry
  split
  · next ht => exact h.right t (by omega) i
  · exact h.cap i

theorem prior_nonneg (h : Recoverable X n shared A v) (t : ℕ) :
    0 ≤ priorCarry X n shared t := by
  cases t
  · simp
  · simpa using h.carry_nonneg _

theorem prior_cap (h : Recoverable X n shared A v) (t : ℕ) :
    priorCarry X n shared t ≤ v := by
  cases t
  · simpa using h.cap
  · simpa using h.carry_cap _

theorem recovered_join (h : Recoverable X n shared A v) (i : O) {t : ℕ}
    (ht : t ∈ (recoverySpan n).links) : Joins (recover X n shared) i t := by
  have ht' := (mem_Ico.mp ht).2
  change t < 3*n-1 at ht'
  obtain ⟨u, hu⟩ : ∃ u, t = 3*u ∨ t = 3*u+1 ∨ t = 3*u+2 := ⟨t/3, by omega⟩
  rcases hu with rfl | rfl | rfl
  · constructor <;> simp [recover_before, recover_actual, emptyMoment]
  · have he : 3*u+1+1 = 3*u+2 := by omega
    constructor <;> simp [recover_actual, he, recover_after, emptyMoment]
  · have he : 3*u+2+1 = 3*(u+1) := by omega
    constructor <;> simp only [recover_after, he, recover_before, emptyMoment, priorCarry_succ]
    · exact h.monotone u (by omega) i
    · intro hne
      exact if_neg (fun he => hne he.2.2)

theorem runs (h : Recoverable X n shared A v) :
    Runs (recover X n shared) (singleLayout v) (recoverySpan n) univ A 1 := by
  refine ⟨⟨single_regular _ _ h.cap, fun t ht i hi => (hi (mem_univ i)).elim,
    fun i hi t ht _ => h.recovered_join i ht, ?_, ?_⟩, recovery_good h.nonempty, h.width, ?_⟩
  · intro i _ t ht
    obtain ⟨u, hu, rfl | rfl | rfl⟩ := recover_time ht
    · rw [recover_before]
      exact h.prior_cap u i
    · rw [recover_actual]
      exact h.left u hu i
    · rw [recover_after]
      exact h.right u hu i
  · intro i _ t ht
    obtain ⟨u, hu, rfl | rfl | rfl⟩ := recover_time ht
    · rw [recover_before]
      exact h.left u hu i
    · rw [recover_actual]
      exact h.right u hu i
    · rw [recover_after]
      exact h.carry_cap u i
  · intro t ht
    obtain ⟨u, hu, rfl | rfl | rfl⟩ := recover_time ht
    · rw [recover_before]
      exact empty_valid (h.valid u hu) (h.prior_nonneg u) (h.valid u hu).left zero_le_one
    · rw [recover_actual]
      exact h.valid u hu
    · rw [recover_after]
      exact empty_valid (h.valid u hu) (h.valid u hu).right (h.carry_nonneg u) zero_le_one

end Recoverable

end VASS.Ordinary.Raw.Terminal.Redemption.FL
