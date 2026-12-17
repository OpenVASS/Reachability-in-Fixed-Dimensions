import Statements.WeightedFilter
import Proofs.Upper.PriceFilter.Theorem

/-! The unfiltered dual gap on the whole plan bounds that
of any fractional subfamily, term by term. Apply the same
price adjustment to every choice of fractions. -/

namespace VASS.Linear.Timeline

open Matrix

variable {I J K D : Type} {n h t : ℕ}
    [Fintype I] [Fintype J] [Fintype K] [Fintype D]
    {P : Job n I J} {v : K → Step n I J} {x y : K → ℝ} {w : D → Step n I J}
    {m : Fin (n+1) → I → ℝ} {a : J → ℝ} {r η : ℝ} {i : I} {j : J}
    {B δ : ℝ} {q : Quote I J} {z : Step n I J}

theorem Certificate.fraction (hc : Certificate P v x m a η) (hp : Plan P v x)
    (hy : y ≤ x) : cost v y n ≤ revenue v y m a n + η := by
  apply sub_le_iff_le_add'.mp
  apply le_trans _ (sub_le_iff_le_add'.mpr ((hp.gap_le hc).2 n))
  simp only [cost,revenue,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro k _
  rw [if_pos (v k).time.isLt,if_pos (v k).time.isLt,if_pos (v k).time.isLt,
    if_pos (v k).time.isLt,← mul_sub,← mul_sub]
  exact mul_le_mul_of_nonneg_right (hy k) (sub_nonneg.mpr (hc.control k))

theorem adjusted_weighted (hp : Plan P v x) (hc : Certificate P v x m a (δ^2))
    (hb : 0 ≤ B) (hδ : 0 < δ) (he : B*((n:ℝ)+1)*δ ≤ 1)
    (hv : ∀ k, (v k).Bounded B) :
    (adjusted m a B δ hb hδ).Weighted v x B δ := by
  intro y hy hx
  have hu := revenue_change hc.cuts hc.fees hb hδ he hv hy n
  have ht := mul_le_mul_of_nonneg_left (hc.fraction hp hx) hb
  have h : 3*B/4 * cost v y n ≤ (adjusted m a B δ hb hδ).revenue v y n + B*δ^2 := by
    linarith only [hu,ht]
  simpa [cost,Quote.revenue] using h

theorem weighted_filter : WeightedFilter := by
  intro n I J _ _ P B δ hb hδ he hz hsol
  have hb' := zero_le_one.trans hb
  obtain ⟨K,fi,v,x,hp,ht⟩ := timed_prices P (δ^2) (fun z h => (hz z h).1) hsol (sq_pos_of_pos hδ)
  refine ⟨K,fi,v,x,hp,?_⟩
  intro D _ w hw
  obtain ⟨m,a,hc,hj,_,_,hg,_⟩ := ht w hw
  exact ⟨adjusted m a B δ hb' hδ,
    fun j => profit_le hc.cuts hc.fees hb' hδ he (hz _ (hw j)) (hj j),
    jump_charge hp hc.cuts hb' hδ hg,adjusted_weighted hp hc hb' hδ he (fun k => hz _ (hp.legal k))⟩

end VASS.Linear.Timeline
