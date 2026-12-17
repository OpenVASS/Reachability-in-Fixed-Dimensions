import Statements.Visits

/-!
OP, simultaneous correction. The exterior variable set also contains
the private variables of the sides. Their independence is expressed by
being able to initialize any one interval without changing the readings
on the other intervals. Counts and stocks are private by construction.
The visit and column counts and the sets of side tests may vary.
-/

namespace VASS.Linear.Ordered
open Visits

structure Family (I X J T : Type) (U : I → Type) (d : ℕ) (s c : I → ℕ) where
  L : J → X → ℤ
  mark : T → X → ℤ
  part : (i : I) → Visits X Empty (U i) d (s i) (c i)
  level : I → J → Fin d → ℤ

namespace Family

variable {I X J T : Type} {U : I → Type} {d : ℕ} {s c : I → ℕ}
    (F : Family I X J T U d s c)

structure Valid (M : ℕ) : Prop where
  positive : 1 ≤ M
  equations : Fits M F.L
  marks : Fits M F.mark
  parts : ∀ i, (F.part i).Valid M
  levels : ∀ i, Fits M (F.level i)
  kills : ∀ i j z, z ∈ (F.part i).space → evaluate (F.level i j) z = 0

abbrev Private (d s c : ℕ) := (Fin s × Fin c) ⊕ (Fin (s+1) × Fin d)

variable [Fintype X]

def Same (i : I) (x y : X → ℝ) :=
  project (F.part i).left x = project (F.part i).left y ∧
  project (F.part i).right x = project (F.part i).right y ∧
  ∀ t, evaluate ((F.part i).O t) x = evaluate ((F.part i).O t) y

def Initialize :=
  ∀ i x, RealStrict F.L F.mark x →
    ∃ y, RealStrict F.L F.mark y ∧ Positive (F.part i).O y ∧
      Available (F.part i).active (project (F.part i).left y) ∧
      Available (F.part i).active (project (F.part i).right y) ∧
      project (F.part i).left y - project (F.part i).right y ∈ (F.part i).space ∧
      ∀ j, j ≠ i → F.Same j y x

def Separate (w : X → ℝ) (R : ℝ) :=
  ∀ i, ∃ u, Cut F.mark w u ∧ Cut (F.part i).O w u ∧
    project (F.part i).left u = project (F.part i).left w ∧ project (F.part i).right u = 0 ∧
    (∀ j, |evaluate (F.L j) u - evaluate (F.level i j) (project (F.part i).left w)| ≤ R) ∧
    ∀ j, j ≠ i → F.Same j u w ∨ F.Same j u 0

structure Design (w : X → ℝ) (n : (i : I) → Fin (s i) → Fin (c i) → ℝ)
    (z : (i : I) → Fin (s i+1) → Stock d) (R : ℝ) (E : I → ℝ) : Prop where
  nonneg : 0 ≤ R
  inputs : ∀ x, 0 ≤ w x
  equations : ∀ j, |evaluate (F.L j) w| ≤ R
  marks : ∀ t, 0 ≤ evaluate (F.mark t) w
  parts : ∀ i, (F.part i).Design w (n i) (z i) (E i)

/-- An integer assignment meeting all the requirements on S with
margin at least one. Each bound is on individual variables. -/
def Solves (S : Finset I) (B : ℕ) :=
  ∃ x : X → ℕ, Strict F.L F.mark x ∧ Bounded B x ∧
    ∀ i ∈ S, ∃ y : Private d (s i) (c i) → ℕ, Bounded B y ∧
      Strict (F.part i).equations (F.part i).outputs (Sum.elim x y)

variable [Fintype I] [Fintype J] [Fintype T] [∀ i, Fintype (U i)]

def extent :=
  Fintype.card X + Fintype.card J + Fintype.card T +
    ∑ i, (Fintype.card (Private d (s i) (c i)) + Fintype.card (Equations Empty d (s i)) +
      Fintype.card (Outputs (U i) (F.part i).active (s i) (c i)))

def solutionBound (D M : ℕ) := box (D+D+1) (D+D) M

def exteriorBound (x r t M : ℕ) (R : ℝ) := (r * dualSize x r t M : ℕ)*R

def prices (n : (i : I) → Fin (s i) → Fin (c i) → ℝ)
    (z : (i : I) → Fin (s i+1) → Stock d) (R : ℝ) (E : I → ℝ) (M : ℕ) (i : I) :=
  let D := 2*F.extent
  let B := dualSize D D D M
  ∃ rows, Report ((F.part i).interval (n i) (z i)) rows (priceSize D B M)
    (priceReading D D B (R + E i) (allowance d (s i) M (R + E i)))

end Family

/-- A bounded exterior mark, simultaneous integral success, or
ordered prices using only the reported interval's error. -/
def Simultaneous : Prop :=
  ∀ {I X J T : Type} {U : I → Type} [Fintype I] [Fintype X] [Fintype J] [Fintype T]
    [∀ i, Fintype (U i)] {d : ℕ} {s c : I → ℕ} (F : Family I X J T U d s c)
    (M : ℕ) (w : X → ℝ) (n : (i : I) → Fin (s i) → Fin (c i) → ℝ)
    (z : (i : I) → Fin (s i+1) → Stock d) (R : ℝ) (E : I → ℝ),
    F.Valid M → F.Initialize → F.Separate w R → F.Design w n z R E →
    (∃ t, evaluate (F.mark t) w ≤ Family.exteriorBound
      (Fintype.card X) (Fintype.card J) (Fintype.card T) M R) ∨
    F.Solves Finset.univ (Family.solutionBound (2*F.extent) M) ∨
    ∃ i, F.prices n z R E M i

end VASS.Linear.Ordered
