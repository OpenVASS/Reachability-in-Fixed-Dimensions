import Statements.FaceBound
import Statements.Central

/-! Equation descriptions of an integral span. The number of supplied
generators need not enter the coefficient bound. The same selected
rows suffice for real geometry and rational lattice correction. -/

namespace VASS.Linear.Grouping
open Ordered

variable {I : Type} {d : ℕ}

def generated (A : I → Price d) : Space d :=
  Submodule.span ℝ (Set.range fun i => liftRow (A i))

def SmallSpace (H : Space d) (M : ℕ) :=
  ∃ S : Set (Price d), (∀ a ∈ S, PriceBound a M) ∧ Submodule.span ℝ (liftRow '' S) = H

def CoordinateSelection : Prop :=
  ∀ {I : Type} {d : ℕ} (A : I → Price d) (M : ℕ), Fits M A →
    ∃ (h : ℕ) (r : Fin h → I) (c : Fin h → Fin d) (L : Fin d → Price d),
      h ≤ d ∧ Function.Injective r ∧ Function.Injective c ∧
      (square A r c).det ≠ 0 ∧ generated (A ∘ r) = generated A ∧
      Fits (minorSize d M) L ∧ Defines L (generated A) ∧
      ∀ v : Price d, liftRow v ∈ generated A ↔ InSpace (fun j i => A i j) v

def SmallEquations : Prop :=
  ∀ {d : ℕ} (H : Space d) (M : ℕ), SmallSpace H M →
    ∃ A : Fin d → Price d, Fits (minorSize d M) A ∧ Defines A H

def GeneratedFace : Prop :=
  ∀ {d : ℕ} (H : Space d) (f : Price d) (M E B : ℕ) (x : Fin d → ℕ),
    SmallSpace H M → Above H f ∨ Below H f → PriceBound f B →
    Level H E x → (read f x).natAbs ≤ B →
    ∀ i, Vanishes H f i → x i ≤ faceSize d d (minorSize d M) E B

end VASS.Linear.Grouping
