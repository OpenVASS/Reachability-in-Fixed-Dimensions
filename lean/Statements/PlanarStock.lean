import Statements.ShortStock

/-! LC §1. Choose a shortest rescaling at a vertex of the feasible
set. Between consecutive supporting-line contacts, a local
perturbation bounds the number of positive coefficients. -/

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Linear.Selection Finset

namespace StockPath

variable {d n l p r s : ℕ} {m : Fin n → Stock d} {a b c f : Fin n → ℝ}
  {J : Finset (Fin d)} {α : Stock d} {i : Fin d} {k : Fin n} {x y t : ℝ}

structure Feasible (J : Finset (Fin d)) (α : Stock d) (m : Fin n → Stock d)
    (a : Fin n → ℝ) : Prop where
  positive : ∀ k, 0 ≤ a k
  endpt : ∑ k, rescale m a k = ∑ k, m k
  cost : (∑ k, variation (rescale m a k)) ≤ ∑ k, variation (m k)
  paid : Keeps J α (rescale m a)

structure Optimal (J : Finset (Fin d)) (α : Stock d) (m : Fin n → Stock d)
    (a : Fin n → ℝ) : Prop extends Feasible J α m a where
  least : ∀ b, Feasible J α m b → ∑ k, a k ≤ ∑ k, b k
  vertex : ∀ b c, Feasible J α m b → Feasible J α m c →
    (∀ k, b k + c k = 2 * a k) → b = c

noncomputable def active (a : Fin n → ℝ) (l r : ℕ) :=
  univ.filter fun k => l ≤ k.val ∧ k.val < r ∧ 0 < a k

def pos (m : Fin n → Stock d) (a : Fin n → ℝ) (s : ℕ) := beforeSum (rescale m a) s

def Contact (J : Finset (Fin d)) (α : Stock d) (m : Fin n → Stock d)
    (a : Fin n → ℝ) (i : Fin d) (k : Fin n) :=
  i ∈ J ∧ (∃ t, m t i ≠ 0) ∧ 0 < a k ∧ α i + pos m a (k.val+1) i = 0

def Unbroken (J : Finset (Fin d)) (α : Stock d) (m : Fin n → Stock d)
    (a : Fin n → ℝ) (l r : ℕ) :=
  ∀ i k, Contact J α m a i k → l ≤ k.val → k.val+1 < r → False

/-- Two successive chords cannot cancel after removing fractions
of them if at least one of the removed pieces is nonempty. -/
def InOrder (m : Fin n → Stock d) (a : Fin n → ℝ) :=
  ∀ l p r, l ≤ p → p ≤ r → ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    ((0 < x ∧ (active a l p).Nonempty) ∨ (0 < y ∧ (active a p r).Nonempty)) →
    x • (pos m a p - pos m a l) + y • (pos m a r - pos m a p) ≠ 0

def PlanarStock : Prop :=
  ∀ {d n : ℕ} (J : Finset (Fin d)) (α : Stock d) (m : Fin n → Stock d),
    Keeps J α m → ∃ a, Optimal J α m a ∧ InOrder m a ∧
      ∀ l r, Unbroken J α m a l r → (active a l r).card ≤ 2*d

end StockPath
end VASS.Ordinary.Raw.Terminal
