import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators

/-! FL Section 3.2. Ordered real prices are rounded without drift,
with one jump charged per mesh unit of price increase. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

def Rounding : Prop :=
  ∀ {n : ℕ} (I : Type) [Fintype I] (p : Fin n → I → ℝ),
    Monotone p → ∀ θ : ℝ, 0 < θ →
    ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (q : Ω → Fin n → I → ℝ),
      0 ≤ w ∧ (∑ ω, w ω) = 1 ∧ (∀ ω, Monotone (q ω)) ∧
      (∀ ω t i, |q ω t i - p t i| ≤ θ) ∧
      (∀ t i, (∑ ω, w ω * q ω t i) = p t i) ∧
      ∀ t u, t ≤ u → ∀ i,
        (∑ ω, w ω * (if q ω t i < q ω u i then θ else 0)) ≤ p u i - p t i

end VASS.Ordinary.Raw.Terminal.Redemption.FL
