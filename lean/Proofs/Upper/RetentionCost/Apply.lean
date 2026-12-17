import Proofs.Upper.RetentionCost.Motion

namespace VASS.Linear.Timeline

open Matrix

variable {I J K D : Type} {n h t : ℕ}
    [Fintype I] [Fintype J] [Fintype K]
    {P : Job n I J} {v : K → Step n I J} {x : K → ℝ} {w : D → Step n I J}
    {m : Fin (n+1) → I → ℝ} {a : J → ℝ} {r η : ℝ} {i : I} {j : J}
    {B δ : ℝ} {q : Quote I J} {z : Step n I J}
    {g : ℕ} {k : K} {F : Account I} {date : K → ℕ} {c : K → I → ℝ}
    {C X Y : ℝ}

theorem PriceTests.prefix_bound (ht : PriceTests v w B C) (hp : Plan P v x)
    (hc : P.Consistent) (hc' : 0 ≤ C) (hj : q.jumps P v x ≤ δ)
    (hw : ∀ j, q.profit (w j) ≤ 2 * B * (w j).cost) (hh : h ≤ n) (hh' : 0 < h) :
    q.revenue v x h ≤ C * (q.active P v x h + 2 * δ) + B / 4 * cost v x h := by
  obtain ⟨hf,hr,hi,he,hz,hs,hl⟩ := reverse_payment P v x q h hc hp hh
  have hb := ht h (q.back P v x h) q (reverseDate h ∘ v) (through v x h) hh' hf hr
  have ha : -((q.back P v x h).value (reverseDate h ∘ v) (q.reverseChange ∘ v) (through v x h))
      ≤ C * (size ((q.back P v x h).input 0) + (q.back P v x h).charge h)
        + B / 4 * ∑ k, through v x h k * (v k).cost := by
    apply hb
    intro k hk j htime
    have hv : (v k).time.val < h := by
      by_contra hn
      simp [through,hn] at hk
    have hv' : (w j).time.val < h := by rw [htime]; exact hv
    have hd : (reverseDate h ∘ v) k = reverseDate h (w j) := by
      simp [reverseDate,htime]
    rw [hd,hz _ hv']
    exact neg_le_neg (hw j)
  rw [hs,neg_neg,size,hi,hl] at ha
  exact ha.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (he.trans (mul_le_mul_of_nonneg_left hj zero_le_two))) hc') le_rfl)

theorem prefix_cost (ht : PriceTests v w B C) (hp : Plan P v x)
    (hc : P.Consistent) (hc' : 1 ≤ C) (hj : q.jumps P v x ≤ δ)
    (hw : ∀ j, q.profit (w j) ≤ 2 * B * (w j).cost)
    (hr : ∀ h, 3 * B / 4 * cost v x h ≤ q.revenue v x h + B * δ^2)
    (hd : 0 < δ) (he : B * δ ≤ 1) (hh : h ≤ n) :
    B * cost v x h ≤ 2 * C * (q.active P v x h + 3 * δ) := by
  have h₀ : 0 ≤ C := zero_le_one.trans hc'
  by_cases hh' : 0 < h
  · have hu := ht.prefix_bound hp hc h₀ hj hw hh hh'
    have he' : B * δ^2 ≤ C * δ := by
      rw [sq,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (he.trans hc') hd.le
    linarith only [hr h,hu,he']
  have hz : cost v x h = 0 := by simp [cost,show h = 0 by omega]
  rw [hz,mul_zero]
  exact mul_nonneg (mul_nonneg zero_le_two h₀)
    (add_nonneg (hp.active_nonneg hc.request q hh) (by positivity))

end VASS.Linear.Timeline
