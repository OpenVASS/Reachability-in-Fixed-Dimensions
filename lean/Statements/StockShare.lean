import Statements.HiddenDirection
import Statements.StockCredit
import Mathlib.Data.Real.Archimedean

/-! The distance tests in SH (2) and OT (2)–(3). We use Euclidean distance,
written as an infimum of admissible radii. The coordinates in a physical
allowance are its total change and its variation budget. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Linear Linear.Ordered Linear.Grouping Linear.Ledger

abbrev Allowance (d : ℕ) := Stock d × Stock d

def radii {d : ℕ} (H : Space d) (T : Finset (Fin d)) (x : Stock d) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ v ∈ H, ∑ i ∈ T, (x i - v i)^2 ≤ r^2}

noncomputable def gap {d : ℕ} (H : Space d) (T : Finset (Fin d)) (x : Stock d) :=
  sInf (radii H T x)

def Represents {d : ℕ} (H : Space d) (T : Finset (Fin d)) (x : Stock d) :=
  ∃ v ∈ H, ∀ i ∈ T, x i = v i

def BelowRows {d : ℕ} {I : Type} (A : I → Allowance d →ₗ[ℝ] ℝ)
    (u v : Allowance d) :=
  ∀ i, A i u ≤ A i v

def Face {d : ℕ} {I : Type} (H : Space d) (A : I → Allowance d →ₗ[ℝ] ℝ)
    (v : Allowance d) (r : ℝ) (w : Allowance d) :=
  w.1 ∈ H ∧ (∀ i, 0 ≤ A i w) ∧ ∀ i, A i v < r → A i w = 0

/-- The quantitative conditions on a share, with D the older set of tests
and R the current set. The credit cap is γ and its usable portion is ρ γ. -/
structure Share {d : ℕ} {I : Type} (H : Space d) (D R : Finset (Fin d))
    (A : I → Allowance d →ₗ[ℝ] ℝ) (x : Stock d) (v s : Allowance d)
    (γ η ρ : ℝ) : Prop where
  subset : R ⊆ D
  credit : 0 ≤ γ
  size : 0 < η ∧ η ≤ 1
  fraction : 0 < ρ ∧ ρ ≤ 1
  covers : ∀ T ⊆ R, 0 < gap H T x → ∀ i, gap H T x ≤ A i v → η * gap H T x ≤ A i s
  determines : ∀ T ⊆ R, γ < gap H T x →
    ∀ y z, Face H A v (gap H T x) y → Face H A v (gap H T x) z →
      (∀ i ∈ R, y.1 i = z.1 i) → ∀ i ∈ D, y.1 i = z.1 i

def InheritShare : Prop :=
  ∀ {d : ℕ} {I : Type} (H : Space d) (D R U : Finset (Fin d))
    (A : I → Allowance d →ₗ[ℝ] ℝ) (x y : Stock d) (v s w : Allowance d)
    (γ η ρ σ ξ : ℝ),
    Share H D R A x v s γ η ρ → U ⊆ R → rankOn H U = rankOn H R →
    0 < σ → σ ≤ 1 → 0 < ξ → ξ ≤ 1 →
    Represents H U (y - σ • x) → BelowRows A w (σ • v) →
    Share H D U A y w (ξ • s) (σ * γ) (ξ * η) (ξ * ρ)

def ZeroShare : Prop :=
  ∀ {d : ℕ} {I : Type} (H : Space d) (D R : Finset (Fin d))
    (A : I → Allowance d →ₗ[ℝ] ℝ) (x : Stock d) (v : Allowance d),
    R ⊆ D → rankOn H R = R.card →
      Share H D R A x v 0 0 1 1 ∧
      ∀ (p q f g u w : List (Stock d)), Receipt H D R p q f g u w →
        travel Finset.univ u + travel Finset.univ w ≤ 0 →
        Supported D H → Preserves p q

end VASS.Ordinary.Raw.Terminal.Redemption
