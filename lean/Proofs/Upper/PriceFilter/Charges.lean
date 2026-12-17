import Proofs.Upper.PriceFilter.Activation

namespace VASS.Linear.Timeline

open Matrix

variable {I J K D : Type} {n h t : ℕ}
    [Fintype I] [Fintype K] [Fintype D]
    {P : Job n I J} {v : K → Step n I J} {x : K → ℝ} {w : D → Step n I J}
    {m : Fin (n+1) → I → ℝ} {a : J → ℝ} {r η : ℝ} {i : I} {j : J}
    {B δ : ℝ} {q : Quote I J} {z : Step n I J}

omit [Fintype I] in
theorem Plan.excess_nonneg (hp : Plan P v x) (k : Fin (n+1)) (i : I) :
    0 ≤ P.stock v x k i - P.need k i :=
  sub_nonneg.mpr (hp.paid k (Nat.le_of_lt_succ k.isLt) i)

theorem jump_charge (hp : Plan P v x) (hm : 0 ≤ m) (hb : 0 ≤ B)
    (hδ : 0 < δ) (hg : stockGap P v x m ≤ δ^2) :
    (adjusted m a B δ hb hδ).jumps P v x ≤ δ := by
  apply le_of_mul_le_mul_left _ hδ
  rw [← sq]
  refine le_trans ?_ hg
  simp only [Quote.jumps,stockGap,Finset.mul_sum,dotProduct,Pi.sub_apply]
  apply Finset.sum_le_sum
  intro k _
  apply Finset.sum_le_sum
  intro i _
  have hs := hp.excess_nonneg k i
  split
  · rename_i h
    have hu := mul_le_mul_of_nonneg_right (jump_large h.1 h.2.2) hs
    simpa [Job.need,h.2.1.ne] using hu
  rw [mul_zero]
  exact mul_nonneg (hm k i) hs

theorem last_gap (hp : Plan P v x) (hm : 0 ≤ m) :
    ∑ i, m (Fin.last n) i * (P.stock v x n i - P.request i) ≤ stockGap P v x m := by
  have h (k : Fin (n+1)) (_ : k ∈ Finset.univ) :
      0 ≤ m k ⬝ᵥ (P.stock v x k - P.need k) :=
    dotProduct_nonneg_of_nonneg (hm k) (hp.excess_nonneg k)
  simpa only [Job.need,Fin.val_last,if_true,dotProduct,Pi.sub_apply,stockGap] using
    Finset.single_le_sum h (Finset.mem_univ (Fin.last n))

theorem exit_charge (hp : Plan P v x) (hm : 0 ≤ m) (hb : 0 ≤ B)
    (hδ : 0 < δ) (hg : stockGap P v x m ≤ δ^2) (hy : 0 ≤ P.request) :
    (adjusted m a B δ hb hδ).active P v x n ≤ (∑ i, P.request i) + B * δ^2 := by
  refine le_trans ?_ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    ((last_gap hp hm).trans hg) hb))
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hs : 0 ≤ P.stock v x n i - P.request i := by
    simpa [Job.need] using hp.excess_nonneg (Fin.last n) i
  split
  · rename_i h
    linarith only [mul_le_mul_of_nonneg_right (active_large hm h) hs]
  exact add_nonneg (hy i) (mul_nonneg hb (mul_nonneg (hm _ i) hs))

end VASS.Linear.Timeline
