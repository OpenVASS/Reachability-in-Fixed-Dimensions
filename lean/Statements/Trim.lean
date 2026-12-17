import Statements.Supplied

/-! Removing a large multiple of a vector from a balanced
inventory, subject to an upper limit on the multiple, the cost of
a closed access walk, and a lower limit on all residual counts. -/

namespace VASS.Ordinary.Raw.Reward

open Rounding

def Trim : Prop :=
  ∃ c, ∀ {d m : ℕ} (G : List (Arc d)) (x y : Config d) (C : Fin m → List (Arc d))
    (W u : List (Arc d)) (z : Row d) (n : Fin m → ℕ) (L X N q : ℕ),
    0 < L → d ≤ L → G.length ≤ L → BoundUpdates G L →
    Catalogue G C → m ≤ L → Walk G x.pc W y.pc → W.length ≤ L →
    Walk G x.pc u x.pc → (∀ i, (z i).natAbs ≤ L*L) →
    0 < X → u.length ≤ X → q ≤ X →
    Balance C W x y n → (∀ t, u.length + q ≤ n t) →
    (∀ i, ((y.stock i : ℤ) - x.stock i - (N : ℤ)*z i).natAbs ≤ X*L) →
    ∃ (P : ℕ) (r : Fin m → ℕ), P ≤ N ∧
      (∀ t, q ≤ r t ∧ r t ≤ X*elementary c L) ∧
      ∀ i, (y.stock i : ℤ) = x.stock i + effect u i + (P : ℤ)*z i +
        volume C r i + effect W i

end VASS.Ordinary.Raw.Reward
