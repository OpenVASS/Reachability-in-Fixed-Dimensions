import Statements.Served

/-! Comparing two mixed guards by a nonnegative price. The
hypothesis on simple cycles has no a priori coefficient bound. -/

namespace VASS.Ordinary.Raw

variable {d : ℕ}

def Dominates (G : List (Arc d)) (i j : Fin d) :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ∀ c, SimpleCycle G c →
    (b : ℤ)*effect c j ≤ (a : ℤ)*effect c i

def compareBound (L : ℕ) := L*L+L*L + L*((L*L)*L+(L*L)*L)

structure Comparison (p : Price d) (G : List (Arc d)) (i j : Fin d) (M : ℕ) : Prop where
  proper : p.Proper G
  small : p.Small M
  sign : ∀ q, p.potential q ≤ 0
  form : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ∀ x : Stocking d,
    Linear.read p.row x = (a : ℤ)*x i - (b : ℤ)*x j

def ComparisonRule : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (L : ℕ) (i j : Fin d),
    G.length ≤ L → BoundUpdates G L → Separated G → i ≠ j →
    BothSigns G i → BothSigns G j → Dominates G i j →
    ∃ p : Price d, Comparison p G i j (compareBound L)

/-- In the high region the second guard forces the first.
In the low region the first guard forces the second. -/
def RemoveBoost : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (i j : Fin d) (p : Price d) (M : ℕ),
    i ≠ j → Comparison p G i j M → ∀ (x y : Config d) (w : List (Arc d)) (n : ℕ),
    (M ≤ p.level x → Run G (boost x i n) w (boost y i n) → Run G x w y) ∧
    (p.level y ≤ 0 → Run G (boost x j n) w (boost y j n) → Run G x w y)

end VASS.Ordinary.Raw
