import Proofs.Upper.LineStock.First

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Linear.Selection Finset

variable {d n k B : ℕ} {H : Space d} {J : Finset (Fin d)}
  {α : Stock d} {m : Fin n → Stock d} {a b f : Fin n → ℝ} {x y t : ℝ}

namespace Matching

variable {i j : Fin n} {z u v : ℝ × (Fin n → ℝ)} {S T : Finset (Fin n)}

theorem split_mass (hz : Solvent f z) (hi : 0 < z.2 i * f i) (hj : z.2 j * f j < 0) :
    ∃ x y, 0 ≤ x ∧ x ≤ z.2 i ∧ 0 ≤ y ∧ y ≤ z.2 j ∧
      (x = z.2 i ∨ y = z.2 j) ∧ x*f i + y*f j = 0 ∧ 0 ≤ x*f i ∧ x*f i ≤ z.2 i*f i := by
  have hp : 0 < f i := pos_of_mul_pos_right hi (hz.weights _)
  have hn : 0 < -f j := by
    by_contra! h
    exact hj.not_ge (mul_nonneg (hz.weights _) (neg_nonpos.mp h))
  let t := min (z.2 i * f i) (-(z.2 j * f j))
  have ht : 0 ≤ t := le_min hi.le (neg_nonneg.mpr hj.le)
  have h₁ : t ≤ z.2 i * f i := min_le_left _ _
  have h₂ : t ≤ z.2 j * -f j := by rw [mul_neg];exact min_le_right _ _
  refine ⟨t/f i,t/(-f j),div_nonneg ht hp.le,(div_le_iff₀ hp).mpr h₁,div_nonneg ht hn.le,
    (div_le_iff₀ hn).mpr h₂,?_,?_,?_,?_⟩
  · rcases le_total (z.2 i*f i) (-(z.2 j*f j)) with h|h
    · exact .inl ((div_eq_iff hp.ne').mpr (min_eq_left h))
    · exact .inr ((div_eq_iff hn.ne').mpr (by rw [mul_neg];exact min_eq_right h))
  · have he := div_mul_cancel₀ t hn.ne'
    rw [div_mul_cancel₀ _ hp.ne']
    rw [mul_neg] at he
    linarith
  · rwa [div_mul_cancel₀ _ hp.ne']
  · rwa [div_mul_cancel₀ _ hp.ne']

theorem transfer (hz : Solvent f z) (hi : 0 < z.2 i * f i) (hj : z.2 j * f j < 0)
    (hij : i < j) (h : ∀ k < j, 0 ≤ z.2 k * f k) :
    ∃ u, Pair f u ∧ Solvent f (z-u) ∧ (u.2 i = z.2 i ∨ u.2 j = z.2 j) := by
  obtain ⟨x,y,hx,h₁,hy,h₂,he,hc,hp,hd⟩ := split_mass hz hi hj
  refine ⟨(0,spot i x + spot j y),⟨⟨le_rfl,?_,?_⟩,two_times _ _ _ _⟩,subtract hz.cash ?_ ?_,?_⟩
  · intro k
    exact add_nonneg (ite_nonneg hx le_rfl) (ite_nonneg hy le_rfl)
  · intro k
    rw [double]
    by_cases hk : j.val < k
    · rw [if_pos (lt_trans (Fin.lt_def.mp hij) hk),if_pos hk,hc]
    rw [if_neg hk,add_zero]
    exact ite_nonneg hp le_rfl
  · intro k
    by_cases hki : k = i
    · simpa [spot,hki,hij.ne] using h₁
    by_cases hkj : k = j
    · simpa [spot,hkj,hij.ne'] using h₂
    simpa [spot,hki,hkj] using hz.weights k
  · intro k
    rw [double]
    by_cases hk : j.val < k
    · rw [if_pos (lt_trans (Fin.lt_def.mp hij) hk),if_pos hk,hc]
      exact hz.floor _
    rw [if_neg hk,add_zero]
    split
    · exact hd.trans (hz.high (fun t ht => h _ (ht.trans_le (le_of_not_gt hk))) ‹_›)
    exact hz.floor _
  · simpa [spot,hij.ne,hij.ne'] using he

end Matching
end VASS.Ordinary.Raw.Terminal
