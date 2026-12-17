import Statements.Propagation
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
Geometry of the price catalogue argument. H is the real direction
space. A row acts by restriction to H, including when its ambient
representative is not uniquely determined.
-/

namespace VASS.Linear.Grouping
open Ordered

abbrev Space (d : ℕ) := Submodule ℝ (Stock d)
abbrev Price (d : ℕ) := Fin d → ℤ

variable {d : ℕ}

noncomputable def dimension (H : Space d) := Module.finrank ℝ H

def cone (H : Space d) := {x : Stock d | x ∈ H ∧ ∀ i, 0 ≤ x i}

def Positive (H : Space d) :=
  ∃ (D : Finset (Fin d)) (a : Stock d), Supported D H ∧ a ∈ H ∧ Available D a

def Active (H : Space d) (f : Price d) := ∃ x ∈ H, evaluate f x ≠ 0

def wall (H : Space d) (f : Price d) : Space d :=
  Submodule.span ℝ {x : Stock d | x ∈ H ∧ evaluate f x = 0}

def face (H : Space d) (f : Price d) := {x ∈ cone H | evaluate f x = 0}

def faceSpace (H : Space d) (f : Price d) := Submodule.span ℝ (face H f)

def Vanishes (H : Space d) (f : Price d) (i : Fin d) :=
  ∀ x ∈ face H f, x i = 0

def Above (H : Space d) (f : Price d) := ∀ x ∈ cone H, 0 ≤ evaluate f x
def Below (H : Space d) (f : Price d) := ∀ x ∈ cone H, evaluate f x ≤ 0

def Mixed (H : Space d) (f : Price d) :=
  (∃ x ∈ cone H, evaluate f x < 0) ∧ ∃ y ∈ cone H, 0 < evaluate f y

def Scale (H : Space d) (f g : Price d) (t : ℝ) :=
  ∀ x ∈ H, evaluate g x = t * evaluate f x

def Increasing (H : Space d) (f g : Price d) :=
  ∀ x ∈ cone H, evaluate f x ≤ evaluate g x

def Spanning : Prop :=
  ∀ {d : ℕ} (H : Space d), Positive H ↔ Submodule.span ℝ (cone H) = H

def ZeroFace : Prop :=
  ∀ {d : ℕ} (H : Space d) (f : Price d), Above H f ∨ Below H f →
    Positive (faceSpace H f) ∧
    ∀ v, v ∈ faceSpace H f ↔ v ∈ H ∧ ∀ i, Vanishes H f i → v i = 0

def MixedWall : Prop :=
  ∀ {d : ℕ} (H : Space d) (f : Price d), Positive H → Mixed H f →
    Positive (wall H f) ∧ faceSpace H f = wall H f ∧
    dimension (wall H f) + 1 = dimension H

def Facet : Prop :=
  ∀ {d : ℕ} (H : Space d) (f : Price d), Active H f → Above H f ∨ Below H f →
    dimension (faceSpace H f) + 1 = dimension H →
    ∃ (j : Fin d) (t : ℝ), t ≠ 0 ∧ Vanishes H f j ∧
      (∀ v ∈ H, evaluate f v = t * v j) ∧
      (∀ v, v ∈ wall H f ↔ v ∈ H ∧ v j = 0)

end VASS.Linear.Grouping
