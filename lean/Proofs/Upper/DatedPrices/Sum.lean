import Proofs.Upper.DatedPrices.Shape

namespace VASS.Ordinary.Travel.Pricing

open Linear Linear.Timeline Finset Matrix Span Shorten
open scoped Classical

variable {d h t a n E M L p k j R : ℕ} {I J K : Type} {A : Data} {b m : ℝ}
    {T : K → Term d I J} {F W : Account I} {date : K → ℕ} {x : K → ℝ}
    {y : I → ℝ} {U V P : Finset I} {i : I} {u : K}

namespace Dated

variable [Fintype K]

theorem by_date (hd : ∀ a, date a < h ∨ x a = 0) (f : K → ℝ) :
    (span h).total (fun t => ∑ a, if date a = t then x a * f a else 0) = x ⬝ᵥ f := by
  rw [Span.total,times,sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rcases hd a with ht|he
  · simp [ht]
  simp [he]

variable [Fintype I] [DecidableEq I]

theorem cost (hf : Dated F h date T x A b) (W : Account I) :
    (track W date T x).cost (span h) = x ⬝ᵥ costs T := by
  rw [Track.cost,← by_date hf.dates]
  refine sum_congr rfl fun t _ => sum_congr rfl fun a _ => ?_
  by_cases ht : date a = t
  · by_cases he : x a = 0
    · simp [track,he,ht]
    simp [track,costs,here,ht,he]
  simp [track,ht]

theorem measure (hf : Dated F h date T x A b) (W : Account I) (E : ℕ) :
    (track W date T x).measure (span h) E = (x ⬝ᵥ lengths T) / E := by
  rw [Track.measure,← by_date hf.dates,Span.total,Span.total,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  by_cases ht : date a = t
  · by_cases he : x a = 0
    · simp [track,he,ht]
    simp [track,wear,Frame.full_error,Shorten.lengths,here,ht,he,div_eq_mul_inv,mul_assoc]
  simp [track,ht]

theorem change (W : Account I) (date : K → ℕ) (T : K → Term d I J) (x : K → ℝ)
    (t : ℕ) (i : I) :
    (track W date T x t).change i = ∑ a, if date a = t then x a * changeOf (T a) i else 0 := by
  refine sum_congr rfl fun a _ => ?_
  by_cases ht : date a = t
  · by_cases he : x a = 0
    · simp [track,he,ht]
    simp [track,here,ht,he,one_eval]
  simp [track,ht]

theorem total_change (hf : Dated F h date T x A b) (W : Account I) (i : I) :
    ((span h).total fun t => (track W date T x t).change i) = ∑ a, x a * changeOf (T a) i := by
  simp_rw [change]
  exact by_date hf.dates (fun a => changeOf (T a) i)

theorem discrepancy (hw : W.Joined F h) (he : Balanced F h date T x V) :
    (track W date T x).discrepancy (span h) V ≤
      ∑ i ∈ V, ∑ t ∈ range (h-1), F.seam t i := by
  refine sum_le_sum fun i hi => le_trans (le_of_eq ?_) (hw.discrepancy i)
  rw [Span.total,times]
  refine sum_congr rfl fun t ht => ?_
  rw [Moment.fault,change,he t (mem_range.mp ht) i hi,add_sub_cancel_left]
  rfl

end Dated

end VASS.Ordinary.Travel.Pricing
