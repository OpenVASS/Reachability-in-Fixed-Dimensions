import Statements.Cut

/-!
Recover prices on a selected interval from a homogeneous system.
A frame records how a local displacement appears in each equation.
In the visit system its rows consist of the balance identity block
at the chosen visit and the common exterior level equations.
-/

namespace VASS.Linear.Ordered

variable {I J T : Type} {d s c : ℕ}

structure Interval (d s c : ℕ) where
  space : Submodule ℝ (Fin d → ℝ)
  column : Fin s → Fin c → Fin d → ℤ
  copies : Fin s → Fin c → ℝ
  stock : Fin s → Fin d → ℝ

def Interval.gain (P : Interval d s c) (k : Fin s) (i : Fin d) :=
  ∑ a, P.copies k a * (P.column k a i : ℝ)

def Next (k l : Fin s) := l.val = k.val + 1

abbrev Frame (J : Type) (d s : ℕ) := Fin s → J → Fin d → ℤ

def charge (a : Fin d → ℤ) (z : Fin d → ℤ) := ∑ i, a i * z i

def liftRow (z : Fin d → ℤ) : Fin d → ℝ := fun i => z i

def liftAt (F : Frame J d s) (k : Fin s) (z : Fin d → ℝ) (j : J) :=
  evaluate (F k j) z

def jump (F : Frame J d s) (k l : Fin s) (j : J) (i : Fin d) :=
  F l j i - F k j i

variable [Fintype I]

def Positive (O : T → I → ℤ) (x : I → ℝ) :=
  (∀ i, 0 ≤ x i) ∧ ∀ t, 0 < evaluate (O t) x

def Probe (L : J → I → ℤ) (O : T → I → ℤ) (p : J → ℝ) :=
  ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧ (∀ t, 0 ≤ evaluate (O t) x) ∧
    ∀ j, evaluate (L j) x = p j

def Sample (L : J → I → ℤ) (O : T → I → ℤ) (w : I → ℝ) (p : J → ℝ) (R : ℝ) :=
  ∃ x, Cut O w x ∧ ∀ j, |evaluate (L j) x - p j| ≤ R

/-- The six tests are primal conditions. They contain no price
multipliers. A defect is permitted at just one visit at a time. -/
structure Tests (L : J → I → ℤ) (O : T → I → ℤ) (w : I → ℝ)
    (P : Interval d s c) (F : Frame J d s) (R' : ℝ) : Prop where
  copies : ∀ k a, 0 ≤ P.copies k a
  stocks : ∀ k i, 0 ≤ P.stock k i
  defect : ∀ k, ∃ z ∈ P.space, ∃ x, Positive O x ∧
    ∀ j, evaluate (L j) x = liftAt F k z j
  count : ∀ k a, Probe L O (liftAt F k (liftRow (P.column k a)))
  internal : ∀ k l, Next k l → ∀ i, Probe L O (fun j => (jump F k l j i : ℝ))
  entry : ∀ k, Sample L O w (liftAt F k (P.stock k)) R'
  load : ∀ k, Sample L O w (liftAt F k (P.gain k)) 0
  change : ∀ k l, Next k l →
    Sample L O w (fun j => evaluate (jump F k l j) (P.stock l)) 0

/-- The row differences are taken in physical coordinate order. -/
structure Report (P : Interval d s c) (rows : Fin s → Fin d → ℤ) (N : ℕ) (Q : ℝ) : Prop where
  bound : ∀ k i, (rows k i).natAbs ≤ N
  active : ∀ k, ∃ z ∈ P.space, evaluate (rows k) z ≠ 0
  cycles : ∀ k a, 0 ≤ charge (rows k) (P.column k a)
  ordered : ∀ k l, Next k l → ∀ i, rows k i ≤ rows l i
  entry : ∀ k, |evaluate (rows k) (P.stock k)| ≤ Q
  load : ∀ k, 0 ≤ evaluate (rows k) (P.gain k) ∧ evaluate (rows k) (P.gain k) ≤ Q
  change : ∀ k l, Next k l → 0 ≤ evaluate (rows l - rows k) (P.stock l) ∧
    evaluate (rows l - rows k) (P.stock l) ≤ Q

def priceSize (r B M : ℕ) := r * (B*M)
def priceReading (r t B : ℕ) (R R' : ℝ) := cutSize r t B R + (r*B : ℕ)*R'

def Alternative : Prop :=
  ∀ {I J T : Type} [Fintype I] [Fintype J] [Fintype T] {d s c : ℕ}
    (L : J → I → ℤ) (O : T → I → ℤ) (w : I → ℝ)
    (P : Interval d s c) (F : Frame J d s) (M : ℕ) (R R' : ℝ),
    1 ≤ M → Fits M L → Fits M O → (∀ k, Fits M (F k)) →
    0 ≤ R → 0 ≤ R' → Approximate L O w R → Tests L O w P F R' →
    let a := Fintype.card I
    let r := Fintype.card J
    let t := Fintype.card T
    let B := dualSize a r t M
    (∃ x, Strict L O x ∧ Bounded (box (a+t+1) (r+t) M) x) ∨
    ∃ rows, Report P rows (priceSize r B M) (priceReading r t B R R')

end VASS.Linear.Ordered
