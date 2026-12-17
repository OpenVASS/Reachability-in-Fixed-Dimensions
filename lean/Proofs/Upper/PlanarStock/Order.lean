import Proofs.Upper.PlanarStock.Trim

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Linear.Selection Finset

namespace StockPath

variable {d n l p r s : ℕ} {m : Fin n → Stock d} {a b c f : Fin n → ℝ}
  {J : Finset (Fin d)} {α : Stock d} {i : Fin d} {k : Fin n} {x y t : ℝ}

theorem blend {u v z : ℝ} (hu : 0 ≤ z + u) (hv : 0 ≤ z + v)
    (hx : 0 ≤ x) (hx' : x ≤ 1) : 0 ≤ z + (u - x * (u - v)) := by
  linarith [mul_nonneg (sub_nonneg.mpr hx') hu,mul_nonneg hx hv]

variable (hl : l ≤ p) (hr : p ≤ r)
  (he : x • (pos m a p - pos m a l) + y • (pos m a r - pos m a p) = 0)

include hl hr he

theorem trim_end (hs : r ≤ s) : pos m (trim a l p r x y) s = pos m a s := by
  rw [trim_pos,min_eq_right (hr.trans hs),min_eq_right (hl.trans (hr.trans hs)),
    min_eq_right hs,sub_sub,he,sub_zero]

theorem trim_safe (h : Feasible J α m a) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) : Keeps J α (rescale m (trim a l p r x y)) := by
  intro i hi s
  change 0 ≤ α i + pos m (trim a l p r x y) s i
  have h₀ (b : ℕ) : 0 ≤ α i + pos m a b i := h.paid i hi b
  rcases le_total s l with hs|hs
  · rw [trim_pos,min_eq_left (hs.trans hl),min_eq_left hs,min_eq_left (hs.trans (hl.trans hr))]
    simpa using h₀ s
  rcases le_total r s with ht|ht
  · rw [trim_end hl hr he ht]
    exact h₀ s
  rw [trim_pos,min_eq_right hs,min_eq_left ht]
  rcases le_total s p with hp|hp
  · rw [min_eq_left hp,sub_self,smul_zero,sub_zero,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,Pi.sub_apply]
    exact blend (h₀ s) (h₀ l) hx hx'
  rw [min_eq_right hp,Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  have he' := congrFun he i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.zero_apply] at he'
  linarith [blend (h₀ s) (h₀ r) hy hy']

theorem trim_feasible (h : Feasible J α m a) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) : Feasible J α m (trim a l p r x y) := by
  have hb := trim_bounds h.positive hl hr hx hx' hy hy'
  have h₁ := fun k => (hb k).1
  refine ⟨h₁,?_,(cost_mono m h₁ (fun k => (hb k).2)).trans h.cost,
    trim_safe hl hr he h hx hx' hy hy'⟩
  have hz := trim_end hl hr he (Nat.le_max_left r n)
  rw [pos_full _ _ (Nat.le_max_right ..),pos_full _ _ (Nat.le_max_right ..),h.endpt] at hz
  exact hz

omit hl hr he in
theorem Optimal.in_order (h : Optimal J α m a) : InOrder m a := by
  intro l p r hl hr x y hx hx' hy hy' hn he
  obtain ⟨k,hk⟩ := trim_strict hl hr hn
  have hb := trim_bounds h.positive hl hr hx hx' hy hy'
  exact (h.least _ (trim_feasible hl hr he h.toFeasible hx hx' hy hy')).not_gt
    (sum_lt_sum (fun k _ => (hb k).2) ⟨k,mem_univ _,hk⟩)

end StockPath
end VASS.Ordinary.Raw.Terminal
