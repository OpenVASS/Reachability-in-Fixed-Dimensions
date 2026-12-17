import Statements.DatedSchedule
import Proofs.Upper.WeightedAccount.Theorem

/-! Relate the records to the weighted physical movements both
at one date and after summing over all dates. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Travel Linear Linear.Ordered Linear.Ledger Linear.Timeline Retain Matrix
open Linear.Grouping Travel.Pricing

variable {d n P D L H C E : ℕ} {S : Positions d n P} {T R O U : Finset (Fin d)}
    {V : Space d} {G : List (Arc d)} {A : Chunk d} {I : Letter d P}
    {x y z : Stock d} {p q : List (Stock d)} {α β δ ε s M F : ℝ} {i : Fin d}
    {K : Type} [Fintype K] {f : Fin n → Stock d} {ρ : ℕ → Stock d}
    {a : ℕ → ℝ} {power : ℕ → ℕ} {W : Schedule S D L O T x s power K}

namespace Schedule
variable (W)

theorem fractions (ha : Sample U x (List.ofFn W.moves) a M F) :
    0 ≤ W.sample a ∧ W.sample a ≤ W.weight := by
  have h (k) := ha.weights (W.date k) (by simp)
  exact ⟨fun k => mul_nonneg (h k).1 (W.nonneg k),
    fun k => mul_le_of_le_one_left (W.nonneg k) (h k).2⟩

theorem sample_row (a : ℕ → ℝ) (t : Fin n) (i : Fin d) :
    a t * W.moves t i =
      ∑ k, if W.date k = t then W.sample a k * liftRow (effect (W.word k)) i else 0 := by
  rw [W.actual.change,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : W.date k = t
  · simp [sample,h,mul_assoc]
  · simp [h]

theorem readings_eq (k : K) :
    changeOf (W.terms k) = mask O (liftRow (effect (W.word k))) :=
  (W.encoded k).change

theorem balances (h : U ⊆ O) (a : ℕ → ℝ) (z : Stock d) :
    Pricing.Balanced (book U x (List.ofFn W.moves) W.rate a z) n
      (fun k => (W.date k).val) W.terms (W.sample a) U := by
  intro t ht i hi
  have hp : t < (List.ofFn W.moves).length := by simpa using ht
  simp only [book, Pi.smul_apply, smul_eq_mul, mask_at, if_pos hi]
  rw [List.take_succ_eq_append_getElem hp,List.sum_append,List.sum_singleton,
    List.getElem_ofFn,← add_assoc,Pi.add_apply,mul_add]
  congr 1
  refine (W.sample_row a ⟨t,ht⟩ i).trans ?_
  apply Finset.sum_congr rfl
  intro k _
  simp only [W.readings_eq,mask_at,if_pos (h hi),Fin.ext_iff]

theorem sum_dates {ι : Type} [Fintype ι] [DecidableEq ι] (t : K → ι) (v : K → ℝ) :
    (∑ j, ∑ k, if t k = j then v k else 0) = ∑ k, v k := by
  rw [Finset.sum_comm]
  simp

theorem total_change (a : ℕ → ℝ) (i : Fin d) :
    (∑ k, W.sample a k * changeOf (W.terms k) i) =
      mask O (discount W.moves a).sum i := by
  simp only [W.readings_eq,mask_at]
  by_cases hi : i ∈ O
  · simp only [if_pos hi,discount,List.sum_ofFn,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    simp_rw [W.sample_row]
    exact (sum_dates W.date (fun k => W.sample a k * liftRow (effect (W.word k)) i)).symm
  · simp [hi]

theorem common_total (U : Finset (Fin d)) (a : ℕ → ℝ) :
    (∑ i ∈ Finset.univ \ U, |∑ k, W.sample a k * changeOf (W.terms k) i|) =
      travel (O \ U) [(discount W.moves a).sum] := by
  simp_rw [W.total_change,mask_at]
  simp only [apply_ite abs,abs_zero,← Finset.sum_filter]
  have h : (Finset.univ \ U).filter (· ∈ O) = O \ U := by
    ext i
    simp [and_comm]
  rw [h,travel,mass,expense_cons,expense_nil,add_zero]
  rfl

end Schedule

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
