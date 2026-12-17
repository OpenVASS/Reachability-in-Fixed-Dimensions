import Proofs.Upper.EditSelection.Idles

/-! Supply precisely the unused part of the input as idle stock.
This realizes the prescribed flow, including at positions with no
retained option. -/

namespace VASS.Ordinary.Travel.Pricing

open Linear Linear.Timeline Linear.Edit Finset Matrix Shorten
open scoped Classical

namespace Edits

variable {I J U : Type} {d k h t L M C R r E n : ℕ} {T : ℕ → Finset I}
    {A : Lot d I J} {G : U → Lot d I J} {p : ℕ → I → ℝ} {z : J → ℝ}
    {x : U → ℝ} {i : I} {j : J} {u : U} {c : ℝ}
    {B D : ℕ} {s : Finset ℕ} {P : Rates I J} {F : Flow I}

@[simp] theorem waiting_time (d J) (T : ℕ → Finset I) (t : ℕ) (i : I) :
    (waiting d J T t i).item.time = t := by
  unfold waiting
  split <;> rfl

@[simp] theorem waiting_obs (d J) (T : ℕ → Finset I) (t : ℕ) (i : I) :
    (waiting d J T t i).item.obs = 0 := by
  unfold waiting
  split <;> rfl

theorem waiting_match (d J) (T : ℕ → Finset I) (t : ℕ) (i : I) :
    (waiting d J T t i).item.output = (waiting d J T t i).item.input := by
  unfold waiting
  split <;> rfl

variable [Fintype U]

noncomputable def padded (G : U → Lot d I J) (F : Flow I) (x : U → ℝ) (h : ℕ) :
    Plus U I h → ℝ :=
  Sum.elim x (fun q => F.input q.1 q.2 - Edit.left (items G) x q.1 q.2)

theorem padded_zero (hg : ∀ u, (G u).Valid h k L M T) (hf : F.Fits h T (items G) x c)
    (t : Fin h) (hi : i ∉ T t) : padded G F x h (.inr (t,i)) = 0 := by
  have he : Edit.left (items G) x t i = 0 := by
    refine sum_eq_zero fun u _ => ?_
    split
    · next hu =>
      have hs : i ∉ T (G u).item.time := hu.symm ▸ hi
      exact mul_eq_zero_of_right _ ((hg u).free i hs).1
    rfl
  simp only [padded,Sum.elim_inr,hf.supported t t.isLt i hi,he,sub_zero]

variable [Fintype I]

theorem waiting_amount (hg : ∀ u, (G u).Valid h k L M T) (hf : F.Fits h T (items G) x c)
    (ht : t < h) (i : I) :
    (∑ q : Fin h × I, if (waiting d J T q.1 q.2).item.time = t then
        padded G F x h (.inr q) * (waiting d J T q.1 q.2).item.input i else 0) =
      F.input t i - Edit.left (items G) x t i := by
  rw [sum_eq_single (⟨t,ht⟩,i)]
  · rw [waiting_time,if_pos rfl]
    by_cases hi : i ∈ T t
    · simp [waiting,hi,idle,padded]
    have e := padded_zero hg hf ⟨t,ht⟩ hi
    rw [e,zero_mul]
    exact e.symm
  · rintro ⟨u,j⟩ _ e
    rw [waiting_time]
    split
    · next hu =>
      have hi : i ≠ j := fun he => e (Prod.ext (Fin.ext hu) he.symm)
      unfold waiting
      split <;> simp [idle,hi]
    rfl
  simp

theorem padded_left (hg : ∀ u, (G u).Valid h k L M T) (hf : F.Fits h T (items G) x c)
    (t : ℕ) (i : I) :
    Edit.left (items (addIdle G T h)) (padded G F x h) t i =
      if t < h then F.input t i else 0 := by
  by_cases ht : t < h
  · rw [if_pos ht,Edit.left,Fintype.sum_sum_type]
    change Edit.left (items G) x t i + _ = _
    exact (congrArg (Edit.left (items G) x t i + ·) (waiting_amount hg hf ht i)).trans (by ring)
  rw [if_neg ht]
  exact sum_eq_zero fun u _ => if_neg (ne_of_lt (lt_of_lt_of_le (added_valid hg u).time
    (le_of_not_gt ht)))

theorem padded_right (hg : ∀ u, (G u).Valid h k L M T) (hf : F.Fits h T (items G) x c)
    (ht : t < h) (i : I) :
    Edit.right (items (addIdle G T h)) (padded G F x h) t i = F.output t i := by
  rw [Edit.right,Fintype.sum_sum_type,hf.same t ht i]
  refine congrArg (Edit.right (items G) x t i + ·) ?_
  simp only [items,addIdle,Sum.elim_inr,waiting_match]
  exact waiting_amount hg hf ht i

theorem padded_obs (G : U → Lot d I J) (T : ℕ → Finset I) (h : ℕ) (F : Flow I) (x : U → ℝ)
    (j : J) :
    Edit.net (items (addIdle G T h)) (padded G F x h) j = Edit.net (items G) x j := by
  simp [Edit.net,Fintype.sum_sum_type,Plus,items,addIdle,padded]

end Edits

end VASS.Ordinary.Travel.Pricing
