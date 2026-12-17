import Mathlib.Data.Nat.Basic

/-! WA D.4. A fixed multiplier permits an entirely integral version.
N measures the edge count, J the charge for maxima, A the target norm,
and U counts slots still eligible for conversion. V records the other
invariants of a state after s multiplications. -/

namespace VASS.Ordinary.Travel.Pricing.Shorten

def multiplier (C E N J : ℕ) := 2 * E * C * (J + C * N) + 1

def limit (C E : ℕ) := 2 * E * C * C + 2

def Normalization : Prop :=
  ∀ {X : Type} (N J A U : X → ℕ) (V : ℕ → X → Prop) (C E : ℕ) (x₀ : X),
    let q := multiplier C E (N x₀) (J x₀)
    V 0 x₀ →
    (∀ s x, s < limit C E → V s x →
      ∃ y, V (s+1) y ∧ N y = q * N x ∧ J y ≤ J x) →
    (∀ s x, s ≤ limit C E → V s x → C * (A x + J x) < N x →
      ∃ y, V s y ∧ J y + C * N y ≤ J x + C * N x ∧
        (N y < N x ∨ (N y = N x ∧ U y < U x))) →
    ∃ s x, s ≤ limit C E ∧ V s x ∧ E * N x ≤ E * C * A x + q ^ s * N x₀

end VASS.Ordinary.Travel.Pricing.Shorten
