import Proofs.Upper.PlanarStock.Position

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Linear.Selection Finset

namespace StockPath

variable {d n l p r s : ℕ} {m : Fin n → Stock d} {a b c f : Fin n → ℝ}
  {J : Finset (Fin d)} {α : Stock d} {i : Fin d} {k : Fin n} {x y t : ℝ}

theorem slack {I : Type} (u : Finset I) (b v : I → ℝ)
    (hb : ∀ i ∈ u, 0 ≤ b i) (hv : ∀ i ∈ u, b i = 0 → v i = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| ≤ ε → ∀ i ∈ u, 0 ≤ b i + t * v i := by
  classical
  let w := u.filter fun i => 0 < b i
  by_cases h : w.Nonempty
  · obtain ⟨i,hi,hm⟩ := exists_min_image w (fun j => b j / (|v j| + 1)) h
    refine ⟨_,div_pos (mem_filter.mp hi).2 (by positivity : 0 < |v i|+1),?_⟩
    intro t ht j hj
    rcases (hb _ hj).eq_or_lt with hz|hz
    · rw [hv _ hj hz.symm,mul_zero,add_zero];exact hz.le
    have h₁ := (le_div_iff₀ (by positivity : 0 < |v j|+1)).mp
      (ht.trans (hm j (mem_filter.mpr ⟨hj,hz⟩)))
    have h₂ : |t * v j| ≤ b j := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
        (abs_nonneg _)).trans h₁
    linarith [(abs_le.mp h₂).1]
  refine ⟨1,zero_lt_one,?_⟩
  intro t _ j hj
  have hz : b j = 0 := le_antisymm
    (not_lt.mp fun ht => h ⟨j,mem_filter.mpr ⟨hj,ht⟩⟩) (hb j hj)
  rw [hv j hj hz,hz,mul_zero,add_zero]

end StockPath
end VASS.Ordinary.Raw.Terminal
