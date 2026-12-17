import Statements.Budgets

/-! Descent with a variable predecessor index. Both the iteration
allowance in one round and the initial weight are set on entry. -/

namespace VASS.Budget

open Ordinary

def IndexedDescent : Prop :=
  ∀ a b, ∃ c, ∀ (j s n : ℕ) (goal : ℕ → Prop) (live : ℕ → ℕ → Prop),
    2 ≤ j → n ≤ elementary a s →
    (∃ x ≤ n, ∃ w ≤ n, live x w) →
    (∀ x w, w ≤ n → live x w →
      ∃ y ≤ (F j)^[elementary b n] (n+x), goal y ∨ ∃ v < w, live y v) →
    ∃ y ≤ cutoff (j+1) c s, goal y

end VASS.Budget
