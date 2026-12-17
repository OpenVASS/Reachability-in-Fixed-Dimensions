import Statements.Family

/-!
Initialization with no movements, OP §4 and TQ (4.1).
Time zero denotes an initially marked site. Positive times are
successive activations on one side, in its own orientation.
-/

namespace VASS.Linear.Ordered

structure Schedule (d n : ℕ) where
  activation : Fin d → Fin (n+1)
  direction : Fin n → Fin d → ℤ
  deduction : ℕ

namespace Schedule

variable {d n : ℕ} (A : Schedule d n)

def tail (r : Fin n → ℝ) (j : Fin (n+1)) :=
  ∑ k, if j < k.succ then r k else 0

def initial (x : Stock d) (r : Fin n → ℝ) (i : Fin d) : ℝ :=
  Fin.cases (motive := fun _ => ℝ) (x i) r (A.activation i)

def test (x : Stock d) (r : Fin n → ℝ) (i : Fin d) :=
  A.initial x r i - A.deduction * tail r (A.activation i)

def movement (r : Fin n → ℝ) : Stock d :=
  ∑ k, r k • liftRow (A.direction k)

def endpoint (x : Stock d) (r : Fin n → ℝ) := x + A.movement r

structure Guarded (D : Finset (Fin d)) (H : Submodule ℝ (Stock d)) (x : Stock d) : Prop where
  nonneg : ∀ i, 0 ≤ x i
  marked : ∀ i ∈ D, A.activation i = 0 → 0 < x i
  mem : ∀ k, liftRow (A.direction k) ∈ H
  earlier : ∀ i ∈ D, ∀ k : Fin n, k.succ < A.activation i → 0 ≤ A.direction k i
  hit : ∀ i ∈ D, ∀ k : Fin n, k.succ = A.activation i → 1 ≤ A.direction k i

def Ready (D : Finset (Fin d)) (x : Stock d) (r : Fin n → ℝ) :=
  (∀ k, 0 < r k) ∧ (∀ i ∈ D, 0 < A.test x r i) ∧ Available D (A.endpoint x r)

end Schedule

def InitializeSide : Prop :=
  ∀ {d n : ℕ} (A : Schedule d n) (D : Finset (Fin d)) (H : Submodule ℝ (Stock d))
    (x : Stock d), Supported D H → A.Guarded D H x →
    ∃ r, A.Ready D x r ∧ A.movement r ∈ H

namespace Family
open Visits

variable {I X J T : Type} {U : I → Type} {d : ℕ} {s c : I → ℕ}
    [Fintype X] (F : Family I X J T U d s c)

/-- At zero movement counts each side row is a stock test or the
endpoint on an active coordinate. Private reserves can vary freely.
This describes the equations of the embedding for arbitrary reserves.
There is no strict positivity requirement on the side rows here. -/
def SideLists :=
  ∀ i x, RealStrict F.L F.mark x →
    ∃ (m n : ℕ) (A : Schedule d m) (B : Schedule d n) (a b : Stock d),
      A.Guarded (F.part i).active (F.part i).space a ∧
      B.Guarded (F.part i).active (F.part i).space b ∧ a-b ∈ (F.part i).space ∧
      ∀ (r : Fin m → ℝ) (q : Fin n → ℝ), (∀ k, 0 ≤ r k) → (∀ k, 0 ≤ q k) →
      ∃ y, RealStrict F.L F.mark y ∧
        project (F.part i).left y = A.endpoint a r ∧
        project (F.part i).right y = B.endpoint b q ∧
        (∀ t, ∃ j ∈ (F.part i).active,
          let v := evaluate ((F.part i).O t) y
          v = A.test a r j ∨ v = B.test b q j ∨
          v = A.endpoint a r j ∨ v = B.endpoint b q j) ∧
        ∀ j, j ≠ i → F.Same j y x

end Family

def InitializeSides : Prop :=
  ∀ {I X J T : Type} {U : I → Type} [Fintype X] {d M : ℕ} {s c : I → ℕ}
    (F : Family I X J T U d s c), F.Valid M → F.SideLists → F.Initialize

end VASS.Linear.Ordered
