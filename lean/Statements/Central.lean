import Statements.Lattice
import Statements.Paths
import Mathlib.Data.Int.ModEq

/-! Exact inventory correction for the central list of visits.
The basis and modulus are selected before the ports, routes and counts.
The stock estimate concerns visit boundaries, where every column has
either been completed or has yet to be used. -/

namespace VASS.Linear

def minorSize (d M : ℕ) := ((d+1)*(M+1))^d

def EntryMinors : Prop :=
  ∀ {I J : Type} [Fintype J] (A : J → I → ℤ) (M : ℕ),
    Fits M A → MinorBound A (minorSize (Fintype.card J) M)

end VASS.Linear

namespace VASS.Ordinary

open Linear

variable {d : ℕ} {I : Type}

/-- Each visit can have its own control graph. The two paths in a visit
are parallel and have a common return path. Shared bridges can be fixed. -/
inductive Parallel (A : Fin d → I → ℤ) : List (Arc d) → List (Arc d) → Prop
  | fixed (w) : Parallel A w w
  | visit {G p q u v} :
      (∀ w, SimpleCycle G w → InSpace A (effect w)) →
      Walk G p u q → Walk G p v q → ReachControl G q p → Parallel A u v
  | append {u v u' v'} :
      Parallel A u v → Parallel A u' v' → Parallel A (u ++ u') (v ++ v')

def ParallelDifference : Prop :=
  ∀ {d : ℕ} {I : Type} (A : Fin d → I → ℤ) (u v : List (Arc d)),
    Parallel A u v → InSpace A (fun j => effect u j - effect v j)

/-- A provisional count is D times a nonnegative integer. Only the h
selected columns need a margin for corrections. The vector t is the
required difference of the ports, and v includes the actual travel. -/
def CentralCorrection : Prop :=
  ∀ {d : ℕ} {I : Type} [Fintype I] (A : Fin d → I → ℤ) (M : ℕ),
    Fits M A →
    let δ := minorSize d M
    ∃ (h : ℕ) (r : Fin h → Fin d) (c : Fin h → I),
      let B := columns A c
      let D := modulus B r
      h ≤ d ∧ Function.Injective c ∧ columnSpace B = columnSpace A ∧ 0 < D ∧ D ≤ δ ∧
      ∀ (u v : List (Arc d)) (t : Row d) (n : I → ℕ) (W : ℕ),
        let K := correctionSize h δ W D
        let old := fun i => D*n i
        Parallel A u v → InSpace A (fun j => t j - effect u j) →
        (∀ j, effect v j ≡ t j [ZMOD (D : ℤ)]) →
        (∀ j, (t j - (effect v j + read (A j) old)).natAbs ≤ W) →
        (∀ k, K ≤ old (c k)) →
        ∃ m : I → ℕ,
          (∀ j, effect v j + read (A j) m = t j) ∧
          (∀ i, (∀ k, c k ≠ i) → m i = old i) ∧
          (∀ i, ((m i : ℤ) - old i).natAbs ≤ K) ∧
          ∀ (j : Fin d) (S : Finset I) (x L : ℤ),
            L + (h * (δ * K) : ℕ) ≤ x + ∑ i ∈ S, A j i * (old i : ℤ) →
            L ≤ x + ∑ i ∈ S, A j i * (m i : ℤ)

end VASS.Ordinary
