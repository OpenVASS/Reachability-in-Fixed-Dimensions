import Proofs.Upper.PlanarStock.Closed

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Linear.Selection Finset

namespace StockPath

variable {d n l p r s : ℕ} {m : Fin n → Stock d} {a b c f : Fin n → ℝ}
  {J : Finset (Fin d)} {α : Stock d} {i : Fin d} {k : Fin n} {x y t : ℝ}

theorem feasible_one (h : Keeps J α m) : Feasible J α m (fun _ => 1) := by
  have he : rescale m (fun _ => 1) = m := funext fun k => one_smul ℝ (m k)
  exact ⟨fun _ => zero_le_one,by rw [he],by rw [he],by rwa [he]⟩

theorem least_weight (h : Keeps J α m) :
    ∃ a, Feasible J α m a ∧ ∀ b, Feasible J α m b → weight a ≤ weight b := by
  obtain ⟨a,⟨ha,hle⟩,hm⟩ :=
    (compact_sublevel J α m (weight fun _ : Fin n => 1)).exists_isMinOn
      ⟨_,feasible_one h,le_rfl⟩ continuous_weight.continuousOn
  refine ⟨a,ha,fun b hb => ?_⟩
  rcases le_total (weight b) (weight fun _ : Fin n => 1) with he|he
  · exact hm ⟨hb,he⟩
  exact hle.trans he

theorem square_strict (he : ∀ k, b k + c k = 2 * a k) (hne : b ≠ c) :
    2 * square a < square b + square c := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hne
  rw [square,square,square,mul_sum,← sum_add_distrib]
  apply sum_lt_sum
  · intro j _
    nlinarith [sq_nonneg (b j - c j),congrArg (fun t : ℝ => t^2) (he j)]
  refine ⟨k,mem_univ k,?_⟩
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hk),congrArg (fun t : ℝ => t^2) (he k)]

/-- The sublevel at the minimum is compact. Maximizing the sum of
squared coefficients on it rules out a nontrivial midpoint. -/
theorem optimal (h : Keeps J α m) : ∃ a, Optimal J α m a := by
  obtain ⟨f,hf,hm⟩ := least_weight h
  obtain ⟨a,⟨ha,he⟩,hx⟩ := (compact_sublevel J α m (weight f)).exists_isMaxOn
    ⟨f,hf,le_rfl⟩ continuous_square.continuousOn
  refine ⟨a,ha,fun b hb => he.trans (hm b hb),?_⟩
  intro b c hb hc h₁
  have h₂ : weight b + weight c = 2 * weight a := by
    rw [weight,weight,weight,← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun k _ => h₁ k
  have hb' := hm b hb
  have hc' := hm c hc
  have h₃ : square b ≤ square a := hx ⟨hb,by linarith⟩
  have h₄ : square c ≤ square a := hx ⟨hc,by linarith⟩
  by_contra hn
  linarith [square_strict h₁ hn]

end StockPath
end VASS.Ordinary.Raw.Terminal
