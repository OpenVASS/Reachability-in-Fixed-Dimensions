import Statements.FLOffsets

/-! Scale disjoint intervals of positions without deleting positions.
The movement at t joins the two cuts t and t+1. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Linear Linear.Ordered Linear.Ledger Linear.Selection

structure Scaling (n : ℕ) where
  parts : Finset ℕ
  left : ℕ → ℕ
  right : ℕ → ℕ
  factor : ℕ → ℝ
  proper : ∀ i ∈ parts, left i < right i
  ends : ∀ i ∈ parts, right i ≤ n
  disjoint : ∀ i ∈ parts, ∀ j ∈ parts, i ≠ j →
    Disjoint (Finset.Ico (left i) (right i)) (Finset.Ico (left j) (right j))
  nonneg : ∀ i ∈ parts, 0 ≤ factor i

namespace Scaling

variable {n d : ℕ}

def steps (X : Scaling n) (i : ℕ) := Finset.Ico (X.left i) (X.right i)

noncomputable def weight (X : Scaling n) (t : ℕ) :=
  ∑ i ∈ X.parts, if t ∈ X.steps i then X.factor i else 0

def shared (X : Scaling n) (t : ℕ) :=
  ∃ i ∈ X.parts, t ∈ X.steps i ∧ t+1 ∈ X.steps i

noncomputable def input (X : Scaling n) (D : Finset (Fin d)) (S : ℕ → Stock d) (t : ℕ) :
    Stock d :=
  fun j => if j ∈ D then X.weight t * S t j else 0

noncomputable def output (X : Scaling n) (D : Finset (Fin d)) (S : ℕ → Stock d) (t : ℕ) :
    Stock d :=
  fun j => if j ∈ D then X.weight t * S (t+1) j else 0

structure Placement (X : Scaling n) (W : Stretches d) (D : Finset (Fin d)) (a b : ℕ)
    (C : ℝ) : Prop where
  count : X.parts.card ≤ W.count
  inside : ∀ i ∈ X.parts, W.cuts a ≤ X.left i ∧ X.right i ≤ W.cuts b
  fits : ∀ i ∈ X.parts, Fits W D (X.left i) (X.right i) (X.factor i) C

end Scaling

end VASS.Ordinary.Raw.Terminal.Redemption.FL
