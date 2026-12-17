import Statements.VisitBudget

/-! WA §6.1. A simultaneous movement can be written as a
nonnegative sum of return words in its closed orthant. A coordinate
which cancels out in the movement vanishes on each new word. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}

def SameSigns (z x : Stock d) :=
  ∀ i, (0 ≤ z i → 0 ≤ x i) ∧ (z i ≤ 0 → x i ≤ 0)

def OrthantReturns : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (T : Finset (Fin d)) (a : ℕ)
    (γ : Row d) (z : Stock d), (∀ i ∈ T, 0 ≤ γ i) → Travel.Offers G T a γ z →
    ∃ n ≤ d, ∃ (w : Fin n → List (Arc d)) (s : Fin n → ℝ),
      let f := fun j => liftRow (effect (w j))
      (∀ j, 0 ≤ s j) ∧ (∀ j, Return G T T γ a (w j)) ∧
      (∀ j, SameSigns z (f j)) ∧ (∑ j, s j • f j) = z ∧
      (∑ j, s j • variation (f j)) = variation z ∧
      ∀ {P : ℕ} (I : Letter d P), (∑ j, s j • spent I [f j]) = spent I [z]

end Retain
end VASS.Ordinary.Raw.Terminal
