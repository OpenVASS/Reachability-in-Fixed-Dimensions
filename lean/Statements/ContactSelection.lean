import Statements.LineContacts

/-! LC Proposition 2. The tree includes both possible answers
to a pool test and shares the exterior subintervals. A failed
prefix is handed to a later calculation with one more store. -/

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Linear.Selection Finset

namespace StockPath

variable {d n l p r s : ℕ} {m : Fin n → Stock d} {a b c f : Fin n → ℝ}
  {J : Finset (Fin d)} {α : Stock d} {i : Fin d} {k : Fin n} {x y t : ℝ}
variable {j u v : Fin n} {H : Space d}
variable {V E N B M : ℕ} {τ : Fin n → Fin V} {I : Finset (Fin d)}

structure PoolCut (m : Fin n → Stock d) (a : Fin n → ℝ) (τ : Fin n → Fin V)
    (l r : ℕ) (j u v k : Fin n) : Prop where
  first : l ≤ j.val
  left : j ≤ u
  inside : u < v
  right : v ≤ k
  last : k.val+1 < r
  same : τ u = τ v
  multiple : ∃ θ : ℝ, 0 < θ ∧
    chord m a (j.val+1) (k.val+1) = θ • chord m a (u.val+1) (v.val+1)

/-- A successful test at v replaces the whole span from just after j
through k. On failure keep the span from just after j through v, and
use the middle child on the rest. Both answers use the outer children. -/
inductive Decisions (m : Fin n → Stock d) (a : Fin n → ℝ) (τ : Fin n → Fin V) (B : ℕ) :
    ℕ → ℕ → ℕ → Prop
  | leaf {l r} : (active a l r).card ≤ B → Decisions m a τ B l r 0
  | test {l r j u v k x y z} : PoolCut m a τ l r j u v k →
      Decisions m a τ B l (j.val+1) x →
      Decisions m a τ B (v.val+1) (k.val+1) y →
      Decisions m a τ B (k.val+1) r z → Decisions m a τ B l r (x+y+z+1)

def ContactSelection : Prop :=
  ∀ {d n : ℕ} (H : Space d) (J : Finset (Fin d)) (α : Stock d) (m : Fin n → Stock d),
    dimension H ≤ 2 → (∀ k, m k ∈ H) → Keeps J α m →
    ∃ a, Feasible J α m a ∧
      ∀ {V : ℕ} (τ : Fin n → Fin V) (l r : ℕ),
        ∃ N, Decisions m a τ ((J.card*V+1)*(2*d)) l r N ∧ 2*N+1 ≤ 3^J.card

end StockPath
end VASS.Ordinary.Raw.Terminal
