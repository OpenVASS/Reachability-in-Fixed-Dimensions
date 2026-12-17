import Proofs.Upper.TrackRows.Slots

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L B D E M R p : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z q : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {y : Layout.Key s O → ℝ}

namespace Track

variable [Fintype I] [Fintype K]

theorem assigned (X : Track d I J K O) (G : Layout O) (hr : r ∈ s.parts (G.cut i)) :
    (∑ l : Fin (s.hi+1), |r.total fun t =>
      if l = (G.key s t i).2 then (X t).change i else 0|) =
        |r.total fun t => (X t).change i| := by
  obtain ⟨hg,hs,hw,_⟩ := mem_parts.mp hr
  have he (t) (ht : t ∈ r.times) : G.key s t i = G.key s r.lo i :=
    (Layout.key_eq (hs.times ht) (hs.times hg.lo_mem)).mpr (hw.eq ht hg.lo_mem)
  rw [sum_eq_single (G.key s r.lo i).2]
  · exact congrArg abs (sum_congr rfl fun t ht => by simp [he _ ht])
  · intro l _ hl
    rw [total,sum_eq_zero (fun t ht => by simp [he _ ht,hl]),abs_zero]
  · simp

theorem assigned_sum (X : Track d I J K O) (G : Layout O) (s : Span) (i : O) :
    (∑ l : Fin (s.hi+1), |flow (X.terms s) (X.columns G s) (X.weights s) (i,l)|) ≤
      ∑ r ∈ s.parts (G.cut i), |r.total fun t => (X t).change i| := by
  let Y (l : Fin (s.hi+1)) (t : ℕ) :=
    if l = (G.key s t i).2 then (X t).change i else 0
  calc
    _ ≤ ∑ l, ∑ r ∈ s.parts (G.cut i), |r.total (Y l)| := by
      apply sum_le_sum
      intro l _
      rw [flow_column,← (parts_divide s (G.cut i)).total]
      exact abs_sum_le_sum_abs ..
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ hr => assigned X G hr

theorem change_zero (h : Follows X G s U) (ht : t ∈ s.times) (hi : i ∉ U) :
    (X t).change i = 0 := by
  simp [Moment.change,flow,(h.live _ ht _ hi).2.2,evaluate]

variable [Fintype O]

theorem bill_le (h : Follows X G s U) (E : ℕ) :
    Pricing.bill (X.terms s) (X.frames s) (X.columns G s) E (X.weights s) ≤
      X.net G s U + X.measure s E := by
  rw [Pricing.bill,sum_wear,Fintype.sum_prod_type]
  refine add_le_add ?_ le_rfl
  rw [← sum_subset (subset_univ U)]
  · exact sum_le_sum fun _ _ => assigned_sum X G s _
  intro i _ hi
  apply sum_eq_zero
  intro l _
  rw [flow_column,total,sum_eq_zero (fun t ht => by simp [change_zero h ht hi]),abs_zero]

theorem measure_nonneg (hx : Runs X G s U A b) (E : ℕ) : 0 ≤ X.measure s E :=
  total_nonneg fun _ ht => Moment.wear_nonneg (hx.valid _ ht).count E

end Track

end VASS.Ordinary.Travel.Pricing
