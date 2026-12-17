import Proofs.Upper.TimedPrices.Dual

namespace VASS.Linear.Timeline

open Matrix

variable {I J K D : Type} {n h t : ℕ}
    [Fintype I] [Fintype J] [Fintype K] [Fintype D]
    {P : Job n I J} {v : K → Step n I J} {x : K → ℝ} {w : D → Step n I J}
    {m : Fin (n+1) → I → ℝ} {a : J → ℝ} {r η : ℝ} {i : I} {j : J}

omit [Fintype I] in
theorem price_nonneg (hm : 0 ≤ m) (t : ℕ) : 0 ≤ price m t := by
  intro i
  apply Finset.sum_nonneg
  intro h _
  split
  · exact hm h i
  exact le_rfl

omit [Fintype I] in
theorem price_antitone (hm : 0 ≤ m) : Antitone (price m) := by
  intro s t h i
  apply Finset.sum_le_sum
  intro k _
  split
  · rename_i ht
    rw [if_pos (lt_of_le_of_lt h ht)]
  split
  · exact hm k i
  exact le_rfl

omit [Fintype I] in
theorem price_step (m : Fin (n+1) → I → ℝ) (k : Fin n) (i : I) :
    price m k i = price m (k.val+1) i + m k.succ i := by
  have ht (t : Fin (n+1)) : (if k.val < t.val then m t i else 0) =
      (if k.val + 1 < t.val then m t i else 0) + (if t = k.succ then m t i else 0) := by
    by_cases h : t = k.succ
    · subst t; simp
    have he : t.val ≠ k.val + 1 := fun e => h (Fin.ext e)
    simp only [if_neg h,add_zero]
    split <;> split <;> first | rfl | omega
  simp only [price,ht,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]

omit [Fintype J] in
theorem stock_gap_nonneg (hp : Plan P v x) (hm : 0 ≤ m) : 0 ≤ stockGap P v x m :=
  Finset.sum_nonneg fun h _ => dotProduct_nonneg_of_nonneg (hm h)
    (fun i => sub_nonneg.mpr (hp.paid h (Nat.le_of_lt_succ h.isLt) i))

theorem Plan.term_gap (hp : Plan P v x) (hc : Certificate P v x m a η) (h : ℕ) :
    0 ≤ cost v x h - revenue v x m a h ∧
      cost v x h - revenue v x m a h ≤ cost v x n - revenue v x m a n := by
  have h₀ (k : K) := mul_le_mul_of_nonneg_left (hc.control k) (hp.nonneg k)
  simp only [cost,revenue,← Finset.sum_sub_distrib]
  constructor
  · apply Finset.sum_nonneg
    intro k _
    split
    · exact sub_nonneg.mpr (h₀ k)
    exact sub_nonneg.mpr le_rfl
  apply Finset.sum_le_sum
  intro k _
  simp only [if_pos (v k).time.isLt]
  split
  · exact le_rfl
  rw [sub_self]
  exact sub_nonneg.mpr (h₀ k)

theorem Plan.gap_le (hp : Plan P v x) (hc : Certificate P v x m a η) :
    stockGap P v x m ≤ η ∧ ∀ h, cost v x h ≤ revenue v x m a h + η := by
  have hf := dotProduct_nonneg_of_nonneg hc.fees
    (show 0 ≤ P.budget - usage v x from fun j => sub_nonneg.mpr (hp.fees j))
  have he := (le_add_of_nonneg_right hf).trans hc.gap
  refine ⟨(le_add_of_nonneg_left (hp.term_gap hc n).1).trans he,fun h => ?_⟩
  exact sub_le_iff_le_add'.mp ((hp.term_gap hc h).2.trans
    ((le_add_of_nonneg_right (stock_gap_nonneg hp hc.cuts)).trans he))

end VASS.Linear.Timeline
