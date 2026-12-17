import Proofs.Upper.EditSelection.Padded

/-! The idle amounts are nonnegative. Their only contribution to the
total price is a nonnegative difference of cut prices on free sites. -/

namespace VASS.Ordinary.Travel.Pricing

open Linear Linear.Timeline Linear.Edit Finset Matrix Shorten
open scoped Classical

namespace Edits

variable {I J U : Type} {d k h t L M C R r E n : ℕ} {T : ℕ → Finset I}
    {A : Lot d I J} {G : U → Lot d I J} {p : ℕ → I → ℝ} {z : J → ℝ}
    {x : U → ℝ} {i : I} {j : J} {u : U} {c : ℝ}
    {B D : ℕ} {s : Finset ℕ} {P : Rates I J} {F : Flow I}

variable [Fintype U] [Fintype I]

theorem padded_cap (hg : ∀ u, (G u).Valid h k L M T) (hf : F.Fits h T (items G) x c) :
    Edit.Capped h (items (addIdle G T h)) (padded G F x h) c := by
  intro t ht i
  rw [padded_left hg hf,if_pos ht,padded_right hg hf ht]
  exact hf.capped _ ht i

theorem padded_seam (hg : ∀ u, (G u).Valid h k L M T) (hf : F.Fits h T (items G) x c)
    (ht : t ≤ h) (i : I) :
    Edit.seam (items (addIdle G T h)) (padded G F x h) t i = F.mismatch h t i := by
  rw [Edit.seam,padded_left hg hf,Flow.mismatch]
  split_ifs with he hn <;> first | rfl | rw [padded_right hg hf (by omega)]

variable [Fintype J]

theorem padded_charge (hg : ∀ u, (G u).Valid h k L M T) (hf : F.Fits h T (items G) x c) :
    Edit.charge h (items (addIdle G T h)) (padded G F x h) =
      F.charge h + ∑ j, |Edit.net (items G) x j| := by
  simp only [Edit.charge,padded_obs,Flow.charge]
  refine congrArg (· + _) (sum_congr rfl fun i _ => sum_congr rfl fun t ht => ?_)
  rw [padded_seam hg hf (Nat.le_of_lt_succ (mem_range.mp ht))]

theorem padded_value (hg : ∀ u, (G u).Valid h k L M T) (hf : F.Fits h T (items G) x c)
    (hp : P.Box T B) :
    (∑ u, x u * P.value (G u).item) ≤
      ∑ u, padded G F x h u * P.value (items (addIdle G T h) u) := by
  rw [Fintype.sum_sum_type]
  refine le_add_of_nonneg_right (sum_nonneg ?_)
  rintro ⟨t,i⟩ _
  by_cases hi : i ∈ T t
  · have hh : 0 ≤ padded G F x h (.inr (t,i)) := sub_nonneg.mpr (hf.enough t t.isLt i)
    apply mul_nonneg hh
    simp only [items,addIdle,Sum.elim_inr,waiting,if_pos hi,idle_value]
    exact sub_nonneg.mpr (hp.order t i hi)
  rw [padded_zero hg hf t hi,zero_mul]

theorem value_bound (hg : ∀ u, (G u).Valid h k L M T) (hf : F.Fits h T (items G) x c)
    (hp : P.Box T B) :
    (∑ u, x u * P.value (G u).item) ≤
      (4*B)*(F.charge h + (∑ j, |Edit.net (items G) x j|) + Fintype.card I * c) := by
  have hv := hp.total (v := items (addIdle G T h)) (fun u => (added_valid hg u).time)
    hf.cap (padded_cap hg hf)
  rw [padded_charge hg hf] at hv
  exact (padded_value hg hf hp).trans hv

end Edits

end VASS.Ordinary.Travel.Pricing
