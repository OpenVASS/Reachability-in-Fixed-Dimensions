import Statements.Conic

/-! WA D.1. Branches may share rows on their common path. Each step
keeps the path entries and one scalar that includes all imbalance
strictly below the path. Branching is unbounded. -/

namespace VASS.Linear.Tree

open Finset

variable {K O : Type}

def part (s : Finset K) (label : K → ℕ) (i : ℕ) := s.filter (fun a => label a = i)

def Separate (c : K → Finset O) (s : Finset K) (R : Finset O) (label : K → ℕ) :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ i ∈ c a, i ∈ c b → i ∉ R → label a = label b

inductive Shape (p : ℕ) (c : K → Finset O) :
    ℕ → Finset O → Finset K → Prop where
  | leaf {h P s} : P.card ≤ p → (∀ a ∈ s, c a ⊆ P) → Shape p c h P s
  | node {h P R s} (label : K → ℕ) : P ⊆ R → R.card ≤ p → Separate c s R label →
      (∀ i ∈ s.image label, Shape p c h R (part s label i)) →
      Shape p c (h+1) P s

def balance (v : K → O → ℝ) (s : Finset K) (x : K → ℝ) (i : O) :=
  ∑ a ∈ s, x a * v a i

noncomputable def score [Fintype O] [DecidableEq O] (v : K → O → ℝ)
    (w : K → ℝ) (r : ℝ) (P : Finset O) (s : Finset K) (x : K → ℝ) :=
  (∑ a ∈ s, x a * w a) - r * ∑ i ∈ univ \ P, |balance v s x i|

def TreeSparsity : Prop :=
  ∀ {K O : Type} [Fintype O] [DecidableEq O] (p h : ℕ) (c : K → Finset O) (P : Finset O)
    (s : Finset K) (v : K → O → ℝ) (w : K → ℝ) (r : ℝ) (x : K → ℝ),
    Shape p c h P s → (∀ a ∈ s, ∀ i ∉ c a, v a i = 0) → (∀ a ∈ s, 0 ≤ x a) →
    ∃ (t : Finset K) (y : K → ℝ), t ⊆ s ∧ t.card ≤ (p+1)^(h+1) ∧
      (∀ a ∈ t, 0 ≤ y a) ∧ (∀ i ∈ P, balance v t y i = balance v s x i) ∧
      score v w r P t y = score v w r P s x

end VASS.Linear.Tree
