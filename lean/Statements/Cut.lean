import Statements.StrictSystem

/-!
A quantitative bound on the left side of a dual identity at a cut.
Nonnegative variables may decrease. Each strict output is either
retained exactly or erased. The equations need not hold at the cut.
-/

namespace VASS.Linear

variable {I J T : Type} [Fintype I]

def Approximate (L : J → I → ℤ) (O : T → I → ℤ) (w : I → ℝ) (R : ℝ) :=
  (∀ i, 0 ≤ w i) ∧ (∀ j, |evaluate (L j) w| ≤ R) ∧
    ∀ t, -R ≤ evaluate (O t) w

def Cut (O : T → I → ℤ) (w x : I → ℝ) :=
  (∀ i, 0 ≤ x i ∧ x i ≤ w i) ∧
    ∀ t, evaluate (O t) x = 0 ∨ evaluate (O t) x = evaluate (O t) w

def cutSize (r t B : ℕ) (R : ℝ) := ((r+t)*B : ℕ) * R

/-- The row test p records the exceptional terms at the cut. A separate
allowance R' pays for all the remaining rows and approximation errors. -/
def CutEstimate : Prop :=
  ∀ {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
    (L : J → I → ℤ) (O : T → I → ℤ) (μ : J → ℤ) (α : I → ℕ) (β : T → ℕ)
    (B : ℕ) (w x : I → ℝ) (R : ℝ),
    Certificate L O μ α β → (∀ j, (μ j).natAbs ≤ B) → Bounded B β →
    0 ≤ R → Approximate L O w R → Cut O w x →
    let r := Fintype.card J
    let t := Fintype.card T
    |∑ j, (μ j : ℝ)*evaluate (L j) x| ≤ cutSize r t B R ∧
    ∀ (p : J → ℝ) (R' : ℝ), (∀ j, |evaluate (L j) x - p j| ≤ R') →
      |∑ j, (μ j : ℝ)*p j| ≤ cutSize r t B R + (r*B : ℕ)*R'

end VASS.Linear
