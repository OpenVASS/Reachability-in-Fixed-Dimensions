import Statements.FLRounding
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Proofs.Upper.FLRounding.Mesh

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

theorem rounding : Rounding := by
  classical
  intro n I hI p hp θ hθ
  let s := Finset.univ.image (fun ti : Fin n × I => Int.fract (p ti.1 ti.2 / θ))
  have hs : ∀ a ∈ s, 0 ≤ a ∧ a ≤ 1 := by
    intro a ha
    obtain ⟨ti, _, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  obtain ⟨Ω, inst, w, u, hw, he, _, hr⟩ := finite_thresholds s 1 zero_le_one hs
  let z (ω : Ω) (t : Fin n) (i : I) := meshIndex (u ω) (p t i / θ)
  let q (ω : Ω) (t : Fin n) (i : I) := θ * (z ω t i : ℝ)
  have hm (ω) : Monotone (q ω) := by
    intro t v h i
    exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr
      (mesh_mono _ (div_le_div_of_nonneg_right (hp h i) hθ.le))) hθ.le
  have hq (t i) : (∑ ω, w ω * q ω t i) = p t i := by
    have hti : Int.fract (p t i / θ) ∈ s :=
      Finset.mem_image.mpr ⟨(t,i), Finset.mem_univ _, rfl⟩
    calc
      _ = θ * ∑ ω, w ω * (z ω t i : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
      _ = p t i := by
        rw [show (∑ ω, w ω * (z ω t i : ℝ)) = p t i / θ from
          mesh_mean w u _ he (hr _ hti), mul_div_cancel₀ _ hθ.ne']
  refine ⟨Ω, inst, w, q, hw, he, hm, ?_, hq, ?_⟩
  · intro ω t i
    have h : q ω t i - p t i = θ * ((z ω t i : ℝ) - p t i / θ) := by
      rw [mul_sub, mul_div_cancel₀ _ hθ.ne']
    rw [h, abs_mul, abs_of_pos hθ]
    exact mul_le_of_le_one_right hθ.le (mesh_close _ _)
  · intro t v h i
    calc
      _ ≤ ∑ ω, w ω * (q ω v i - q ω t i) := by
        refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hw ω)
        split
        next hx =>
          have hlt : z ω t i < z ω v i :=
            Int.cast_lt.mp (lt_of_mul_lt_mul_left hx hθ.le)
          have hle : (z ω t i : ℝ) + 1 ≤ (z ω v i : ℝ) := by
            exact_mod_cast (Int.add_one_le_of_lt hlt)
          rw [le_sub_iff_add_le']
          simpa [q, mul_add] using mul_le_mul_of_nonneg_left hle hθ.le
        next => exact sub_nonneg.mpr (hm ω h i)
      _ = p v i - p t i := by
        simp only [mul_sub, Finset.sum_sub_distrib, hq]

end VASS.Ordinary.Raw.Terminal.Redemption.FL
