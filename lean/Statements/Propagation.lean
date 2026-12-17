import Statements.Ordered

/-!
The local stock calculation for an interval. Gains and stocks may be
real vectors. A cut can be made at any one of the visits.
-/

namespace VASS.Linear.Ordered

abbrev Stock (d : ℕ) := Fin d → ℝ

variable {d s : ℕ}

def Available (D : Finset (Fin d)) (a : Stock d) :=
  (∀ i, 0 ≤ a i) ∧ ∀ i ∈ D, 0 < a i

def Supported (D : Finset (Fin d)) (H : Submodule ℝ (Stock d)) :=
  ∀ z ∈ H, ∀ i ∉ D, z i = 0

def defect (z : Fin (s+1) → Stock d) (g : Fin s → Stock d) (k : Fin s) :=
  z k.castSucc + g k - z k.succ

/-- Scale the two ends by one common factor. Each gain is used
unchanged. Only the chosen balance may now have a defect. -/
def OneDefect : Prop :=
  ∀ {d s : ℕ} (H : Submodule ℝ (Stock d)) (D : Finset (Fin d))
    (a b : Stock d) (g : Fin s → Stock d) (k : Fin s),
    Supported D H → Available D a → Available D b → a-b ∈ H → (∀ j, g j ∈ H) →
    ∃ (t : ℝ) (z : Fin (s+1) → Stock d), 0 < t ∧
      z 0 = t • a ∧ z (Fin.last s) = t • b ∧ (∀ i, Available D (z i)) ∧
      defect z g k ∈ H ∧ ∀ j, j ≠ k → defect z g j = 0

def driftBound (d s M : ℕ) (R : ℝ) := ((s+1)*(d*M) : ℕ)*R

/-- A row vanishing on the interval space reads almost the same value
at every boundary. Include the error at the initial stock. -/
def LevelDrift : Prop :=
  ∀ {d s : ℕ} (a : Stock d) (g : Fin s → Stock d) (z : Fin (s+1) → Stock d)
    (A : Fin d → ℤ) (M : ℕ) (R : ℝ), 0 ≤ R → (∀ j, (A j).natAbs ≤ M) →
    (∀ k, evaluate A (g k) = 0) →
    (∀ i, |a i - z 0 i| ≤ R) → (∀ k i, |defect z g k i| ≤ R) →
    ∀ k, |evaluate A a - evaluate A (z k)| ≤ driftBound d s M R

end VASS.Linear.Ordered
