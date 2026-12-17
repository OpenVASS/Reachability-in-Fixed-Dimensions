import Proofs.Upper.ReversePayment.Account

namespace VASS.Linear.Timeline

open Matrix

variable {I J K D : Type} {n h t : ℕ}
    [Fintype K]
    {P : Job n I J} {v : K → Step n I J} {x : K → ℝ} {w : D → Step n I J}
    {m : Fin (n+1) → I → ℝ} {a : J → ℝ} {r η : ℝ} {i : I} {j : J}
    {B δ : ℝ} {q : Quote I J} {z : Step n I J}
    {g : ℕ} {k : K} {F : Account I} {date : K → ℕ} {c : K → I → ℝ}

theorem reverse_sum (v : K → Step n I J) (x : K → ℝ) (f : K → ℝ) (ht : t < h) :
    (∑ k, if (reverseDate h ∘ v) k = t then through v x h k * f k else 0) =
      ∑ k, if (v k).time.val = h-1-t then x k * f k else 0 := by
  apply Finset.sum_congr rfl
  intro k _
  simp only [Function.comp_apply,reverseDate,through]
  split_ifs <;> first | omega | rfl | simp

theorem reverse_stock_sum (q : Quote I J) (v : K → Step n I J) (x : K → ℝ)
    (ht : t < h) (i : I) :
    (∑ k, if (reverseDate h ∘ v) k = t then
      through v x h k * (q.reverseChange ∘ v) k (.inl i) else 0) =
      if 0 < q.rate (h-1-t) i then
        -(∑ k, if (v k).time.val = h-1-t then x k * (v k).change i else 0)
      else 0 := by
  rw [reverse_sum _ _ (fun k => (q.reverseChange ∘ v) k (.inl i)) ht]
  split
  · rename_i hq
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    split
    · rename_i hk
      simp [Quote.reverseChange,hk,hq]
    simp
  rename_i hq
  apply Finset.sum_eq_zero
  intro k _
  split
  · rename_i hk
    simp [Quote.reverseChange,hk,hq]
  rfl

theorem reverse_balance (P : Job n I J) (v : K → Step n I J) (x : K → ℝ)
    (q : Quote I J) (ht : t < h) (i : I ⊕ J) :
    (q.back P v x h).output t i = (q.back P v x h).input t i +
      ∑ k, if (reverseDate h ∘ v) k = t then through v x h k * (q.reverseChange ∘ v) k i else 0 := by
  have he : h - t = h - 1 - t + 1 := by omega
  rcases i with i|j
  · rw [reverse_stock_sum q v x ht]
    simp only [Quote.back,Quote.carry,Sum.elim_inl,he,stock_step]
    split
    · exact (add_neg_cancel_right ..).symm
    simp
  simp only [Quote.back,Quote.carry,Sum.elim_inr,he]
  rw [unspent_step v x (show h-1-t < h by omega) j]
  congr 1
  exact (reverse_sum v x (fun k => (v k).pay j) ht).symm

end VASS.Linear.Timeline
