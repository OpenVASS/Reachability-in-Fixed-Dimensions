import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

theorem fraction_bounds {d D N M : ℕ}
    (hm : 8*(N+1)*(N+1+d*D)+N+3 ≤ M) (s : ℝ) :
    let δ : ℝ := 4*((N:ℝ)+1)/M
    0 ≤ δ ∧ δ ≤ 1 ∧ N*δ ≤ 1 ∧ d*δ*D ≤ 1/2 ∧
      4*((N:ℝ)+1)*(s/M) = δ*s := by
  have hm' : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hb : (8:ℝ)*(N+1)*(N+1+d*D) ≤ M := by
    exact_mod_cast (show 8*(N+1)*(N+1+d*D) ≤ M by omega)
  dsimp
  refine ⟨by positivity, ?_, ?_, ?_, by ring⟩
  · rw [div_le_iff₀ hm', one_mul]
    nlinarith only [hb, show (0:ℝ) ≤ (N+1)*(N+d*D) by positivity,
      show (0:ℝ) ≤ N by positivity]
  · rw [← mul_div_assoc, div_le_iff₀ hm', one_mul]
    nlinarith only [hb, show (0:ℝ) ≤ (N+1)*(N+2+2*d*D) by positivity]
  · rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hm']
    nlinarith only [hb, show (0:ℝ) ≤ (N+1)*(N+1) by positivity]

end VASS.Ordinary.Raw.Terminal.Redemption.FL
