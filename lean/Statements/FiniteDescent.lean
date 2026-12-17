import Statements.Budgets

/-! Descent on an integer fixed at entry. Each round may perform a batch
of elementary updates. The bound on the batch length is fixed at entry,
even if the current data grow. -/

namespace VASS.Budget

open Ordinary

def FixedDescent : Prop :=
  ∀ a b, ∃ c, ∀ (s n : ℕ) (goal : ℕ → Prop) (live : ℕ → ℕ → Prop),
    n ≤ elementary a s →
    (∃ x ≤ n, ∃ w ≤ n, live x w) →
    (∀ x w, w ≤ n → live x w →
      ∃ y ≤ (elementary b)^[n+1] x, goal y ∨ ∃ v < w, live y v) →
    ∃ y ≤ cutoff 3 c s, goal y

def ElementaryDescent : Prop :=
  ∀ a b, ∃ c, ∀ (s n : ℕ) (goal : ℕ → Prop) (live : ℕ → ℕ → Prop),
    n ≤ elementary a s →
    (∃ x ≤ n, ∃ w ≤ n, live x w) →
    (∀ x w, w ≤ n → live x w →
      ∃ y ≤ (elementary b)^[elementary b n + 1] (n+x), goal y ∨ ∃ v < w, live y v) →
    ∃ y ≤ cutoff 3 c s, goal y

end VASS.Budget
