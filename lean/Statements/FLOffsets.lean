import Statements.OmitTests
import Mathlib.Order.Interval.Finset.Nat

/-! FL §§3–4. The price estimate is used with separate rescalings
of selected whole stretches and with one rescaling of a string. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Linear Linear.Ordered Linear.Ledger Linear.Selection

structure Stretches (d : ℕ) where
  tests : Finset (Fin d)
  basis : Finset (Fin d)
  count : ℕ
  cuts : ℕ → ℕ
  peaks : ℕ → ℕ
  heights : ℕ → ℝ
  stock : ℕ → Stock d
  scale : ℝ

variable {d : ℕ}

noncomputable def Stretches.read (W : Stretches d) (D : Finset (Fin d)) (k : ℕ) :=
  mass D (W.stock k)

/-- Uniform affine bounds on the tested rows outside the basis. -/
structure Geometry (W : Stretches d) (A : ℕ) (offset : Fin d → ℝ) : Prop where
  subset : W.basis ⊆ W.tests
  positive : 0 < W.scale
  ordered : ∀ ⦃i j⦄, i < j → j ≤ W.count → W.cuts i < W.cuts j
  paid : ∀ k j, j ∈ W.tests → 0 ≤ W.stock k j
  affine : ∀ k j, j ∈ W.tests \ W.basis →
    |W.stock k j - offset j| ≤ (A:ℝ)*W.read W.basis k
  endpoint : ∀ i ≤ W.count, W.read W.basis (W.cuts i) ≤ W.scale
  peak : ∀ i < W.count, W.cuts i < W.peaks i ∧ W.peaks i < W.cuts (i+1) ∧
    W.heights i = W.read W.basis (W.peaks i)
  high : ∀ i < W.count, W.scale ≤ W.heights i
  maximum : ∀ i < W.count, ∀ k, W.cuts i ≤ k → k ≤ W.cuts (i+1) →
    W.read W.basis k ≤ W.heights i

structure Available (W : Stretches d) (D : Finset (Fin d)) (a b : ℕ) : Prop where
  retains : W.basis ⊆ D
  subset : D ⊆ W.tests
  ordered : a < b
  ends : b ≤ W.count
  removed : ∀ j ∈ W.tests \ D, ∀ k, W.cuts a ≤ k → k ≤ W.cuts b →
    W.scale ≤ W.stock k j

def Fits (W : Stretches d) (D : Finset (Fin d)) (p q : ℕ) (weight C : ℝ) :=
  0 < weight ∧ weight ≤ 1/W.scale ∧
    ∀ k, p ≤ k → k ≤ q → weight * W.read W.basis k ≤ 1 ∧ weight * W.read D k ≤ C

structure StringEstimate (W : Stretches d) (K : ℕ) : Prop where
  separate : ∀ D a b, Available W D a b → ∀ (I : Finset ℕ), I.Nonempty →
    I ⊆ Finset.Ico a b → ∀ (weight : ℕ → ℝ) (C E : ℝ),
    (∀ i ∈ I, Fits W D (W.cuts i) (W.cuts (i+1)) (weight i) C) →
    (∑ i ∈ I, weight i * (W.read D (W.cuts i) + W.read D (W.cuts (i+1)))) ≤ E →
    (∑ i ∈ I, weight i * W.heights i) ≤ (K:ℝ)*(1+C+E)
  whole : ∀ D a b, Available W D a b → ∀ (weight C E : ℝ),
    Fits W D (W.cuts a) (W.cuts b) weight C →
    weight * (W.read D (W.cuts a) + W.read D (W.cuts b)) ≤ E →
    (∑ i ∈ Finset.Ico a b, weight * W.heights i) ≤ (K:ℝ)*(1+C+E)

def stockFactor (d A : ℕ) := 1+d*A+d

def scaleBound (d A K : ℕ) := 8*K*stockFactor d A+2

def branchBound (d A K : ℕ) := 3*A*scaleBound d A K*K*(1+3*stockFactor d A)

def stretchBound (d A K r : ℕ) := (branchBound d A K+1)^(2*(r+1))

end VASS.Ordinary.Raw.Terminal.Redemption.FL
