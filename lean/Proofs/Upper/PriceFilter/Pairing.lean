import Proofs.Upper.PriceFilter.Prune

namespace VASS.Linear.Timeline

open Matrix

variable {I J K D : Type} {n h t : ℕ}
    [Fintype I] [Fintype J] [Fintype K] [Fintype D]
    {P : Job n I J} {v : K → Step n I J} {x : K → ℝ} {w : D → Step n I J}
    {m : Fin (n+1) → I → ℝ} {a : J → ℝ} {r η : ℝ} {i : I} {j : J}
    {B δ : ℝ} {q : Quote I J} {z : Step n I J}

theorem dot_change {u w : I → ℝ} (hu : ∀ i, |B * u i - w i| ≤ 2) (v : I → ℝ) :
    |B * (u ⬝ᵥ v) - w ⬝ᵥ v| ≤ 2 * ∑ i, |v i| := by
  simp only [dotProduct,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_assoc,← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (hu i) (abs_nonneg _)

theorem profit_change (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ B) (hδ : 0 < δ)
    (he : B*((n:ℝ)+1)*δ ≤ 1) (hz : z.Bounded B) :
    |B * profit m a z - (adjusted m a B δ hb hδ).profit z| ≤ B / 4 * z.cost := by
  let q := adjusted m a B δ hb hδ
  have hs := dot_change (w := q.rate z.time) (rate_change hm hb hδ he z.time) z.change
  have hf := dot_change (w := q.fee) (fee_change ha hb hδ) z.pay
  unfold profit Quote.profit
  rw [mul_sub,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add hs hf).trans (by linarith only [hz.2]))

theorem profit_le (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ B) (hδ : 0 < δ)
    (he : B*((n:ℝ)+1)*δ ≤ 1) (hz : z.Bounded B) (hp : profit m a z ≤ z.cost) :
    (adjusted m a B δ hb hδ).profit z ≤ 2 * B * z.cost := by
  have h := (abs_le.mp (profit_change hm ha hb hδ he hz)).1
  linarith only [h,mul_le_mul_of_nonneg_left hp hb,mul_nonneg hb hz.1]

theorem revenue_change (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ B) (hδ : 0 < δ)
    (he : B*((n:ℝ)+1)*δ ≤ 1) (hv : ∀ k, (v k).Bounded B) (hx : 0 ≤ x) (h : ℕ) :
    B * revenue v x m a h ≤ (adjusted m a B δ hb hδ).revenue v x h + B / 4 * cost v x h := by
  simp only [revenue,Quote.revenue,cost,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  split
  · have hu := (abs_le.mp (profit_change hm ha hb hδ he (hv k))).2
    linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ x k from hx k)]
  simp

end VASS.Linear.Timeline
