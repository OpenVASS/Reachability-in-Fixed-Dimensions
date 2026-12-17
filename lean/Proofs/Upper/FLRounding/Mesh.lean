import Proofs.Upper.FLRounding.Atoms

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

noncomputable def meshIndex (u x : ℝ) : ℤ :=
  ⌊x⌋ + if u < Int.fract x then 1 else 0

theorem mesh_mono (u : ℝ) : Monotone (meshIndex u) := by
  intro x y h
  have he := Int.floor_mono h
  unfold meshIndex
  rcases he.eq_or_lt with he | he
  · have hf : Int.fract x ≤ Int.fract y := by
      unfold Int.fract
      rw [he]
      exact sub_le_sub_right h _
    by_cases hx : u < Int.fract x
    · rw [if_pos hx, if_pos (hx.trans_le hf), he]
    · rw [if_neg hx, he]
      split <;> omega
  · split <;> split <;> omega

theorem mesh_close (u x : ℝ) : |(meshIndex u x : ℝ) - x| ≤ 1 := by
  have h := Int.floor_le x
  have h' := Int.lt_floor_add_one x
  unfold meshIndex
  split <;> simp only [Int.cast_add, Int.cast_one, Int.cast_zero] <;>
    rw [abs_le] <;> constructor <;> linarith

theorem mesh_mean {Ω : Type} [Fintype Ω] (w u : Ω → ℝ) (x : ℝ)
    (hw : (∑ i, w i) = 1)
    (ht : (∑ i, if u i < Int.fract x then w i else 0) = Int.fract x) :
    (∑ i, w i * (meshIndex (u i) x : ℝ)) = x := by
  calc
    _ = ∑ i, (w i * (⌊x⌋ : ℝ) + if u i < Int.fract x then w i else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold meshIndex
      split <;> simp [mul_add]
    _ = x := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul, ht, Int.floor_add_fract]

end VASS.Ordinary.Raw.Terminal.Redemption.FL
