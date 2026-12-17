import Statements.Geometry

/-! Quantitative GC storage on a known level. The homogeneous
coefficient bound M does not include the price or the level offset. -/

namespace VASS.Linear.Grouping
open Ordered

variable {d : ℕ}

def liftMark (x : Fin d → ℕ) : Stock d := fun i => x i

def Defines {J : Type} (A : J → Price d) (H : Space d) :=
  ∀ v, v ∈ H ↔ ∀ j, evaluate (A j) v = 0

def Level (H : Space d) (E : ℕ) (x : Fin d → ℕ) :=
  ∃ r : Stock d, (∀ i, |r i| ≤ E) ∧ liftMark x - r ∈ H

def residualSize (d m M E : ℕ) :=
  d*M*E * (m*((d+2*m)*box (d+2*m) m M))

def faceSize (d m M E B : ℕ) :=
  let b := residualSize d m M E
  b + d*box d m M * (B + d*(B*b))

def PriceBound (f : Price d) (B : ℕ) := ∀ i, (f i).natAbs ≤ B

def FaceEstimate : Prop :=
  ∀ {J : Type} [Fintype J] {d : ℕ} (A : J → Price d) (H : Space d)
    (f : Price d) (M E B : ℕ) (x : Fin d → ℕ), Defines A H → 1 ≤ M → Fits M A →
    Above H f ∨ Below H f → PriceBound f B → Level H E x → (read f x).natAbs ≤ B →
    ∀ i, Vanishes H f i → x i ≤ faceSize d (Fintype.card J) M E B

/-- At a change of kernel, one fixed active coordinate is bounded
whenever both prices have bounded readings. -/
def SeamEstimate : Prop :=
  ∀ {J : Type} [Fintype J] {d : ℕ} (A : J → Price d) (H : Space d)
    (f g : Price d) (M E B : ℕ), Defines A H → 1 ≤ M → Fits M A →
    Increasing H f g → wall H f ≠ wall H g → PriceBound f B → PriceBound g B →
    ∃ i, (∃ v ∈ H, v i ≠ 0) ∧
      ∀ x, Level H E x → (read f x).natAbs ≤ B → (read g x).natAbs ≤ B →
      x i ≤ faceSize d (Fintype.card J) M E (B+B)

end VASS.Linear.Grouping
