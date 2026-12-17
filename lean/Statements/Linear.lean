import Mathlib.Algebra.BigOperators.Fin

/-!
Finite integer systems in nonnegative variables. These definitions
include two quantitative statements used in the upper-bound proof.
-/

namespace VASS.Linear

variable {I J : Type} [Fintype I]

def read (a : I → ℤ) (x : I → ℕ) : ℤ := ∑ i, a i * (x i : ℤ)

def Fits (M : ℕ) (A : J → I → ℤ) : Prop := ∀ j i, (A j i).natAbs ≤ M

def SmallReadings (M : ℕ) (A : J → I → ℤ) (x : I → ℕ) : Prop :=
  ∀ j, (read (A j) x).natAbs ≤ M

def Kernel (A : J → I → ℤ) (v : I → ℕ) : Prop := ∀ j, read (A j) v = 0

/-- Number of possible integer readings of all m rows on rounded
fractions of a solution in d variables. -/
def box (d m M : ℕ) := (2*((d+1)*M)+1)^m

def Bounded (B : ℕ) (x : I → ℕ) := ∀ i, x i ≤ B

/-- Each particular solution has a small remainder and a list of
small nonnegative directions, all inside its own support. -/
def Decomposition : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (M : ℕ) (A : J → I → ℤ) (x : I → ℕ),
    Fits M A → SmallReadings M A x →
    let B := box (Fintype.card I) (Fintype.card J) M
    ∃ (r : I → ℕ) (vs : List (I → ℕ)),
      Bounded B r ∧ (∀ j, read (A j) r = read (A j) x) ∧
      (∀ v ∈ vs, Bounded B v ∧ Kernel A v ∧ ∃ i, 0 < v i) ∧
      ∀ i, x i = r i + (vs.map (fun v => v i)).sum

/-- Section 1 of the even-dimensional upper-bound paper. W is the
unavailable set, D the sites with separate earlier hits. The prescribed
affine levels may differ between hits. Their equations have common
left sides A and uniformly bounded right sides. -/
def SeparateHits : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (M : ℕ) (A : J → I → ℤ) (W D : Set I),
    1 ≤ M → Fits M A →
    let B := box (Fintype.card I) (Fintype.card J + Fintype.card I) M
    (∀ i ∈ D, ∃ x : I → ℕ, SmallReadings M A x ∧ (∀ j ∈ W, x j ≤ M) ∧ B < x i) →
    ∃ v : I → ℕ, Kernel A v ∧ (∀ j ∈ W, v j = 0) ∧ (∀ i ∈ D, 0 < v i) ∧
      Bounded (Fintype.card I * B) v

end VASS.Linear
