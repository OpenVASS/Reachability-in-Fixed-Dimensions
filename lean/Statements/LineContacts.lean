import Statements.PlanarStock

/-! LC §1, at the cuts used for pooling. Each supporting line
provides positively proportional displacements in the full
physical space. Only active incoming steps count as contacts. -/

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Linear.Selection Finset

namespace StockPath

variable {d n l p r s : ℕ} {m : Fin n → Stock d} {a b c f : Fin n → ℝ}
  {J : Finset (Fin d)} {α : Stock d} {i : Fin d} {k : Fin n} {x y t : ℝ}
variable {j u v : Fin n} {H : Space d}

def chord (m : Fin n → Stock d) (a : Fin n → ℝ) (l r : ℕ) := pos m a r - pos m a l

noncomputable def contacts (J : Finset (Fin d)) (α : Stock d) (m : Fin n → Stock d) (a : Fin n → ℝ)
    (l r : ℕ) : Finset (Fin n) := by
  classical
  exact univ.filter fun k => l ≤ k.val ∧ k.val + 1 < r ∧ ∃ i, Contact J α m a i k

def OrderedLines (J : Finset (Fin d)) (α : Stock d) (m : Fin n → Stock d) (a : Fin n → ℝ) :=
  ∀ i j u v k, Contact J α m a i j → Contact J α m a i u →
    Contact J α m a i v → Contact J α m a i k → j ≤ u → u < v → v ≤ k →
    ∃ θ : ℝ, 0 < θ ∧
      chord m a (j.val+1) (k.val+1) = θ • chord m a (u.val+1) (v.val+1)

def LineContacts : Prop :=
  ∀ {d n : ℕ} (H : Space d) (J : Finset (Fin d)) (α : Stock d) (m : Fin n → Stock d),
    dimension H ≤ 2 → (∀ k, m k ∈ H) → Keeps J α m →
    ∃ a, Feasible J α m a ∧ OrderedLines J α m a ∧
      ∀ l r, (active a l r).card ≤ ((contacts J α m a l r).card + 1) * (2*d)

/-- Internal contacts are attributed to the visit of the incoming step. -/
def touches (J : Finset (Fin d)) (α : Stock d) (m : Fin n → Stock d) (a : Fin n → ℝ)
    (l r : ℕ) (i : Fin d) : Set (Fin n) :=
  {k | l ≤ k.val ∧ k.val+1 < r ∧ Contact J α m a i k}

def SingleVisits : Prop :=
  ∀ {d n V : ℕ} (J : Finset (Fin d)) (α : Stock d) (m : Fin n → Stock d)
    (a : Fin n → ℝ) (τ : Fin n → Fin V) (l r : ℕ),
    (∀ l r, (active a l r).card ≤ ((contacts J α m a l r).card + 1) * (2*d)) →
    (∀ i ∈ J, Set.InjOn τ (touches J α m a l r i)) →
    (active a l r).card ≤ (J.card*V+1)*(2*d)

end StockPath
end VASS.Ordinary.Raw.Terminal
