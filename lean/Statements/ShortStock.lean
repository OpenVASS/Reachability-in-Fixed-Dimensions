import Statements.LineStock

/-! A physical line can use opposite tests. One position suffices,
with a weak variation inequality. The disjunction below covers
all three positive cases of WS Theorem 1. -/

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Linear.Selection Finset

variable {d n k B : ℕ} {H : Space d} {J : Finset (Fin d)}
  {α : Stock d} {m : Fin n → Stock d} {a b f : Fin n → ℝ} {x y t : ℝ}

structure ShortStock (J : Finset (Fin d)) (α : Stock d) (m : Fin n → Stock d)
    (a : Fin n → ℝ) (B : ℕ) : Prop where
  nonnegative : ∀ k, 0 ≤ a k
  count : Times B a
  total : ∑ k, rescale m a k = ∑ k, m k
  variation : (∑ k, Linear.Selection.variation (rescale m a k)) ≤
    ∑ k, Linear.Selection.variation (m k)
  paid : Keeps J α (rescale m a)

def Compressible (H : Space d) (J : Finset (Fin d)) :=
  dimension H ≤ 1 ∨ rankOn H J = 0 ∨ PositiveLine H J

def StockCompression : Prop :=
  ∀ {d n : ℕ} (H : Space d) (J : Finset (Fin d))
    (α : Stock d) (m : Fin n → Stock d), (∀ k, m k ∈ H) → Keeps J α m →
    (dimension H ≤ 1 → ∃ a, ShortStock J α m a 1) ∧
    (Compressible H J → ∃ a, ShortStock J α m a (4*d+2))

end VASS.Ordinary.Raw.Terminal
