import Statements.ReversePayment
import Proofs.Upper.PriceFilter.Theorem

namespace VASS.Linear.Timeline

open Matrix

variable {I J K D : Type} {n h t : ℕ}
    [Fintype K]
    {P : Job n I J} {v : K → Step n I J} {x : K → ℝ} {w : D → Step n I J}
    {m : Fin (n+1) → I → ℝ} {a : J → ℝ} {r η : ℝ} {i : I} {j : J}
    {B δ : ℝ} {q : Quote I J} {z : Step n I J}
    {g : ℕ} {k : K} {F : Account I} {date : K → ℕ} {c : K → I → ℝ}

/-- For aligned simultaneous terms the two endpoint tests imply
separate payment of all negative parts at this time. -/
theorem aligned_payment
    (hi : 0 ≤ F.input t i) (ho : 0 ≤ F.output t i)
    (hb : F.output t i = F.input t i + ∑ k, if date k = t then x k * c k i else 0)
    (hs : (∀ k, x k ≠ 0 → date k = t → 0 ≤ c k i) ∨
      (∀ k, x k ≠ 0 → date k = t → c k i ≤ 0)) :
    (∑ k, if date k = t then x k * max (-(c k i)) 0 else 0) ≤ F.input t i := by
  rcases hs with hs|hs
  · apply le_trans _ hi
    apply Finset.sum_nonpos
    intro k _
    split
    · rename_i e
      by_cases hk : x k = 0
      · simp [hk]
      simp [max_eq_right (neg_nonpos.mpr (hs k hk e))]
    exact le_rfl
  have he : (∑ k, if date k = t then x k * max (-(c k i)) 0 else 0) =
      -(∑ k, if date k = t then x k * c k i else 0) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    split
    · rename_i e
      by_cases hk : x k = 0
      · simp [hk]
      simp [max_eq_left (neg_nonneg.mpr (hs k hk e))]
    simp
  linarith only [ho,he,hb]

theorem Plan.stock_nonneg (hp : Plan P v x) (hy : 0 ≤ P.request) (ht : t ≤ n) :
    0 ≤ P.stock v x t := by
  refine le_trans ?_ (hp.paid t ht)
  unfold Job.need
  split
  · exact hy
  exact le_rfl

theorem stock_step (P : Job n I J) (v : K → Step n I J) (x : K → ℝ) (t : ℕ) (i : I) :
    P.stock v x (t+1) i = P.stock v x t i +
      ∑ k, if (v k).time.val = t then x k * (v k).change i else 0 := by
  unfold Job.stock
  rw [add_assoc,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> first | omega | simp

theorem unspent_step (v : K → Step n I J) (x : K → ℝ) (ht : t < h) (j : J) :
    unspent v x h t j = unspent v x h (t+1) j +
      ∑ k, if (v k).time.val = t then x k * (v k).pay j else 0 := by
  unfold unspent
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> first | omega | simp

end VASS.Linear.Timeline
