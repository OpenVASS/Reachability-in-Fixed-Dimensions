import Statements.ContactSelection

/-! LC §3 with a scale interval left over for further selections.
The score through cut r is the maximum old reading up to that cut.
A predicate P X Y specifies which changes are available using
stored readings bounded by X and prior peaks at least Y. -/

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Linear.Selection Finset

namespace StockPath

variable {d n l p r s : ℕ} {m : Fin n → Stock d} {a b c f : Fin n → ℝ}
  {J : Finset (Fin d)} {α : Stock d} {i : Fin d} {k : Fin n} {x y t : ℝ}
variable {j u v : Fin n} {H : Space d}
variable {V E N B M : ℕ} {τ : Fin n → Fin V} {I : Finset (Fin d)}
variable {X Y A C z q g o t₀ t₁ : ℕ} {F W : Finset (Fin d)}
    {U R : ℕ → ℕ} {score : ℕ → Fin d → ℕ}
    {P : ℕ → ℕ → Fin n → Stock d → Prop}

def SmallThrough (score : ℕ → Fin d → ℕ) (F : Finset (Fin d)) (r X : ℕ) :=
  ∀ i ∈ F, score r i ≤ X

def Earlier (score : ℕ → Fin d → ℕ) (W F : Finset (Fin d)) (v : Fin n) (Y : ℕ) :=
  ∀ i ∈ W \ F, Y ≤ score (v.val+1) i

structure Labels (W : Finset (Fin d)) (m : Fin n → Stock d) (score : ℕ → Fin d → ℕ)
    (U : ℕ → ℕ) (P : ℕ → ℕ → Fin n → Stock d → Prop) : Prop where
  readings : Monotone score
  visits : Monotone U
  relax : ∀ {X Y X' Y' k b}, X ≤ X' → Y' ≤ Y → P X Y k b → P X' Y' k b
  direct : ∀ X Y k, ∀ t : ℝ, 0 ≤ t → P X Y k (t • m k)
  pools : ∀ F ⊆ W, ∀ r ≤ n, ∀ X, SmallThrough score F r X →
    ∃ τ : Fin n → Fin (U X), ∀ u v, u < v → v.val < r → τ u = τ v →
      ∀ Y, Earlier score W F v Y → ∀ a : Fin n → ℝ, (∀ k, 0 ≤ a k) →
      ∀ θ : ℝ, 0 < θ → P X Y v (θ • chord m a (u.val+1) (v.val+1))

/-- Each piece keeps its exact endpoint displacement. Only the
positive singleton coefficients and merged changes are charged. -/
inductive Pick (m : Fin n → Stock d) (a : Fin n → ℝ) (P : Fin n → Stock d → Prop) :
    ℕ → ℕ → ℕ → Prop
  | direct {l r} : (∀ k ∈ active a l r, P k (rescale m a k)) →
      Pick m a P l r (active a l r).card
  | pool {l r k} : l ≤ k.val → k.val < r → P k (chord m a l r) → Pick m a P l r 1
  | join {l p r e f} : l ≤ p → p ≤ r → Pick m a P l p e → Pick m a P p r f →
      Pick m a P l r (e+f)

def work (d q : ℕ) := (3*3^d+1)^q

def contactCost (d : ℕ) := work d (d+1)

def leafSize (d V : ℕ) := (d*V+1)*(2*d)+1

def ContactBands : Prop :=
  ∀ {d n : ℕ} (H : Space d) (J W : Finset (Fin d)) (α : Stock d) (m : Fin n → Stock d)
    (score : ℕ → Fin d → ℕ) (U R : ℕ → ℕ) (P : ℕ → ℕ → Fin n → Stock d → Prop)
    (b c z : ℕ), dimension H ≤ 2 → (∀ k, m k ∈ H) → Keeps J α m →
    Labels W m score U P → Monotone R → b + Scan.width d (contactCost d + z) ≤ c →
    ∃ x y, WindowLeft d b c z x y ∧ ∃ a N, Feasible J α m a ∧ Pick m a (P (R x) (R y)) 0 n N ∧
      N ≤ contactCost d * leafSize d (U (R x))

end StockPath
end VASS.Ordinary.Raw.Terminal
