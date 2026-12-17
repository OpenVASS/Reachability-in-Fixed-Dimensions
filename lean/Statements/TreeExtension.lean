import Statements.TreeSparsity
import Statements.ConePrices

/-! WA C.2. A simultaneous extension problem on a tree.
Replacing a required equality by two opposite inequalities covers
both annihilating shifts and prescribed values on selected rows. -/

namespace VASS.Linear.Tree

open Matrix Finset

def extendCost (n o L : ℕ) := n * box (n+o) o (L+1)

def treeCost (p h L : ℕ) :=
  let n := (p+1)^(h+1)
  extendCost n (n*p) L

def TreeExtension : Prop :=
  ∀ {K O : Type} [Fintype K] [Fintype O]
    (p h L : ℕ) (c : K → Finset O) (A : K → O → ℤ) (w : K → ℝ) (r : ℝ),
    Shape p c h ∅ univ → Fits L A → (∀ a, ∀ i ∉ c a, A a i = 0) →
    0 ≤ r → (∀ a, w a ≤ r) → (∃ q, ∀ a, w a ≤ evaluate (A a) q) →
    ∃ q, (∀ a, w a ≤ evaluate (A a) q) ∧ ∀ i, |q i| ≤ treeCost p h L * r

end VASS.Linear.Tree
