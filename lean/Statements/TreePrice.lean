import Statements.TreeSparsity
import Statements.RealPrice

/-! WA C.2 and D. Shared rows A give the changes on the tree.
Private rows V measure deviation from the original space. Rows U
measure deviation after refinement. Only the shared rows are summed
across distinct terms before taking absolute values. -/

namespace VASS.Ordinary.Travel.Pricing.Shorten

open Finset Matrix

variable {d k l L B C D H M R E n p h : ℕ} {I J K O P N : Type}

structure Setup.Prepared (S : Setup) (d j n p h E M D R : ℕ) : Prop where
  valid : S.Valid d j ((p+1)^(h+1))
  count : (p+1)^(h+1) ≤ S.coeff
  rows : (p+n+j)*(p+1)^(h+1) ≤ S.rows
  bound : S.removal ≤ S.coeff
  tests : S.Tests d ((p+1)^(h+1)) E M D R
  rays : rayLimit ((p+1)^(h+1)) S.rows S.input M S.coeff E ≤ D
  precision : 1 ≤ E

variable [Fintype I] [Fintype O] [Fintype N] [Fintype P]

structure LocalRows (S : Setup) (t : Term d I J) (c : Finset O)
    (A : O → Arc d → ℤ) (V : N → Arc d → ℤ) (U : P → Arc d → ℤ)
    (ρ : O → ℝ) (b θ : ℝ) (p M R : ℕ) : Prop where
  ready : t.Ready S.input R b
  counters : t.query.guard.card ≤ S.counters
  small : t.query.Small M
  width : c.card ≤ p
  outside : ∀ i ∉ c, A i = fun _ => 0
  shared : Limited t.query.graph A S.input
  privateRows : Limited t.query.graph V S.input
  bound : ∀ a ∈ t.query.graph, normI (fun i => A i a) + normI (fun i => V i a) ≤ S.coeff
  refined : ∀ a ∈ t.query.graph, normI (fun i => U i a) ≤ S.coeff
  cancel : ∀ w, w ⊆ t.query.graph → w.length ≤ S.removal →
    (∀ i, reading (V i) w = 0) → t.price ⬝ᵥ readings t.map w = ρ ⬝ᵥ readings A w
  refine : ∀ w, w ⊆ t.query.graph → w.length ≤ S.removal →
    (∀ i, reading (V i) w = 0) → |t.price ⬝ᵥ readings t.map w| ≤ threshold S.coeff * θ →
    ∀ i, reading (U i) w = 0

def TreeEstimate [Fintype K] (t : K → Term d I J)
    (A : K → O → Arc d → ℤ) (V : K → N → Arc d → ℤ) (U : K → P → Arc d → ℤ)
    (C E : ℕ) (θ : ℝ) (x : K → ℝ) :=
  E * θ * (x ⬝ᵥ deviations t U) ≤ 2 * (E * (x ⬝ᵥ costs t) +
    θ * priceWeight C * (E * (imbalance (column t A) x + x ⬝ᵥ deviations t V) +
      x ⬝ᵥ lengths t))

def TreePrice : Prop :=
  ∀ {d : ℕ} {I J K O N P : Type} [Fintype K] [Fintype I] [Fintype J]
    [Fintype O] [Fintype N] [Fintype P] (S : Setup) (t : K → Term d I J)
    (c : K → Finset O) (A : K → O → Arc d → ℤ) (V : K → N → Arc d → ℤ)
    (U : K → P → Arc d → ℤ) (ρ : O → ℝ) (b θ : ℝ) (p h E M D R : ℕ) (x : K → ℝ),
    S.Prepared d (Fintype.card J) (Fintype.card N) p h E M D R →
    Linear.Tree.Shape p c h ∅ Finset.univ →
    (∀ a, LocalRows S (t a) (c a) (A a) (V a) (U a) ρ b θ p M R) →
    0 ≤ b → b ≤ θ → 0 ≤ x → TreeEstimate t A V U S.coeff E θ x

end VASS.Ordinary.Travel.Pricing.Shorten
