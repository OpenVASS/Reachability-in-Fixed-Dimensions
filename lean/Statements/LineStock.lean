import Statements.StackStock
import Statements.Conic

/-! WS §1, cases 1 and 2. At most 4d+2 times are needed
when the tested projection has a positive generator. Hidden
directions need not be determined by the tested projection. -/

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Linear.Selection Finset

variable {d n k B : ℕ} {H : Space d} {J : Finset (Fin d)}
  {α : Stock d} {m : Fin n → Stock d} {a b f : Fin n → ℝ} {x y t : ℝ}

def rescale (m : Fin n → Stock d) (a : Fin n → ℝ) (i : Fin n) := a i • m i

def Times (B : ℕ) (a : Fin n → ℝ) :=
  ∃ s : Finset (Fin n), s.card ≤ B ∧ ∀ j ∉ s, a j = 0

structure Saved (J : Finset (Fin d)) (α : Stock d) (m : Fin n → Stock d)
    (a : Fin n → ℝ) (B : ℕ) : Prop where
  nonnegative : ∀ k, 0 ≤ a k
  count : Times B a
  total : ∑ k, rescale m a k = ∑ k, m k
  variation : ∑ k, Linear.Selection.variation (rescale m a k) =
    ∑ k, Linear.Selection.variation (m k)
  paid : Keeps J α (rescale m a)

def LineStock : Prop :=
  ∀ {d n : ℕ} (H : Space d) (J : Finset (Fin d))
    (α : Stock d) (m : Fin n → Stock d), (∀ k, m k ∈ H) → Keeps J α m →
    (rankOn H J = 0 ∨ PositiveLine H J) →
    ∃ a, Saved J α m a (4*d+2)

end VASS.Ordinary.Raw.Terminal
