import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-! Exchange between binary profiles at a fixed set of levels.
At each level we can keep the old trace, use the highest gain or
use an inexpensive trace with the same two endpoint bits. The loss
of the old trace may exceed the entire inexpensive gain. -/

namespace VASS.Ordinary.Raw.Reward.Layers

inductive Pick where
  | old
  | high
  | low
  deriving DecidableEq

def Pick.read (x h l : ℤ) : Pick → ℤ
  | .old => x
  | .high => h
  | .low => l

def exceptions (N : ℕ) := (N+1)*N
def surplus (N : ℕ) := (exceptions N + N)*N

def ExactExchange : Prop :=
  ∀ {I : Type} [Fintype I] (x h l : I → ℤ) (N : ℕ),
    (∀ i, 0 ≤ h i-x i ∧ h i-x i ≤ N ∧ h i-l i ≤ N) →
    (surplus N : ℤ) + ∑ i, l i < ∑ i, x i →
    ∃ f : I → Pick, (Finset.univ.filter fun i => f i = .old).card ≤ exceptions N ∧
      ∑ i, Pick.read (x i) (h i) (l i) (f i) = ∑ i, x i

end VASS.Ordinary.Raw.Reward.Layers
