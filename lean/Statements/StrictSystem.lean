import Statements.Minors
import Mathlib.Data.Real.Basic

/-! A finite system of homogeneous equations and strictly positive
outputs. The unknowns are nonnegative. A certificate of infeasibility
includes a nonzero nonnegative multiplier on the strict outputs. -/

namespace VASS.Linear

variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T]

def Strict (L : J → I → ℤ) (O : T → I → ℤ) (x : I → ℕ) :=
  Kernel L x ∧ ∀ t, 0 < read (O t) x

def evaluate (a : I → ℤ) (x : I → ℝ) : ℝ := ∑ i, (a i : ℝ)*x i

def RealStrict (L : J → I → ℤ) (O : T → I → ℤ) (x : I → ℝ) :=
  (∀ i, 0 ≤ x i) ∧ (∀ j, evaluate (L j) x = 0) ∧ ∀ t, 0 < evaluate (O t) x

def Certificate (L : J → I → ℤ) (O : T → I → ℤ)
    (μ : J → ℤ) (α : I → ℕ) (β : T → ℕ) :=
  (∃ t, 0 < β t) ∧ ∀ i,
    ∑ j, μ j * L j i = α i + ∑ t, (β t : ℤ) * O t i

def dualSize (d r t M : ℕ) := box (2*(r+t)+(d+t+1)) (d+t+1) M

def StrictAlternative : Prop :=
  ∀ {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
    (L : J → I → ℤ) (O : T → I → ℤ) (M : ℕ),
    1 ≤ M → Fits M L → Fits M O →
    let d := Fintype.card I
    let r := Fintype.card J
    let t := Fintype.card T
    let B := dualSize d r t M
    (∃ x, Strict L O x ∧ Bounded (box (d+t+1) (r+t) M) x) ∨
    ∃ μ α β, Certificate L O μ α β ∧ (∀ j, (μ j).natAbs ≤ B) ∧
      Bounded ((r+t)*(B*M)) α ∧ Bounded B β

/-- The real feasibility test has the same outcome. If it succeeds,
coefficient minors control the sum of the integer unknowns. -/
def StrictMinor : Prop :=
  ∀ {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
    (L : J → I → ℤ) (O : T → I → ℤ) (δ : ℕ),
    MinorBound (Sum.elim L O) δ →
    let d := Fintype.card I
    let m := Fintype.card J + Fintype.card T
    (∃ x, RealStrict L O x) ↔
    ∃ x, Strict L O x ∧ (∑ i, x i) ≤ d*((d+m)*δ)

/-- The same identity also holds at a designation with arbitrary
real errors and at a partially erased designation. -/
def DualIdentity : Prop :=
  ∀ {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
    (L : J → I → ℤ) (O : T → I → ℤ) (μ : J → ℤ) (α : I → ℕ) (β : T → ℕ),
    Certificate L O μ α β → ∀ x : I → ℝ,
      ∑ j, (μ j : ℝ)*evaluate (L j) x =
        (∑ i, (α i : ℝ)*x i) + ∑ t, (β t : ℝ)*evaluate (O t) x

end VASS.Linear
