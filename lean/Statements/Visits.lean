import Statements.Propagation

/-!
OP, the selected interval. All other equations and tests live in the
exterior variables X, including the private variables of the two sides.
The two endpoint stocks are copies linked by equations. This permits
errors at either endpoint of the designated interval.
-/

namespace VASS.Linear.Ordered

structure Visits (X J T : Type) (d s c : ℕ) where
  L : J → X → ℤ
  O : T → X → ℤ
  left : Fin d → X → ℤ
  right : Fin d → X → ℤ
  level : J → Fin d → ℤ
  space : Submodule ℝ (Stock d)
  active : Finset (Fin d)
  column : Fin s → Fin c → Fin d → ℤ

namespace Visits

variable {X J T : Type} {d s c : ℕ} (V : Visits X J T d s c)

abbrev Inputs (X : Type) (d s c : ℕ) :=
  X ⊕ (Fin s × Fin c) ⊕ (Fin (s+1) × Fin d)

abbrev Equations (J : Type) (d s : ℕ) :=
  J ⊕ Fin d ⊕ Fin d ⊕ (Fin s × Fin d)

abbrev Outputs (T : Type) (D : Finset (Fin d)) (s c : ℕ) :=
  T ⊕ (Fin s × Fin c) ⊕ (Fin (s+1) × ↥D)

def pack {A : Type} (x : X → A) (n : Fin s → Fin c → A) (z : Fin (s+1) → Fin d → A) :
    Inputs X d s c → A :=
  Sum.elim x (Sum.elim (fun p => n p.1 p.2) (fun p => z p.1 p.2))

def unitRow {U : Type} [DecidableEq U] (i : U) (j : U) : ℤ :=
  if j = i then 1 else 0

def equations : Equations J d s → Inputs X d s c → ℤ
  | .inl j => Sum.elim (V.L j) 0
  | .inr (.inl i) => Sum.elim (V.left i) (Sum.elim 0 (-unitRow (0,i)))
  | .inr (.inr (.inl i)) => Sum.elim (-V.right i) (Sum.elim 0 (unitRow (Fin.last s,i)))
  | .inr (.inr (.inr (k,i))) => Sum.elim 0 (Sum.elim
      (fun p => if p.1 = k then V.column k p.2 i else 0)
      (unitRow (k.castSucc,i) - unitRow (k.succ,i)))

def outputs : Outputs T V.active s c → Inputs X d s c → ℤ
  | .inl t => Sum.elim (V.O t) 0
  | .inr (.inl p) => Sum.elim 0 (Sum.elim (unitRow p) 0)
  | .inr (.inr (k,i)) => Sum.elim 0 (Sum.elim 0 (unitRow (k,i.val)))

def frame (k : Fin s) : Equations J d s → Fin d → ℤ
  | .inl j => V.level j
  | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr (l,i))) => if l = k then unitRow i else 0

def interval (n : Fin s → Fin c → ℝ) (z : Fin (s+1) → Stock d) : Interval d s c :=
  ⟨V.space,V.column,n,fun k => z k.castSucc⟩

def gain (n : Fin s → Fin c → ℝ) (k : Fin s) (i : Fin d) :=
  ∑ a, n k a * (V.column k a i : ℝ)

variable [Fintype X]

def project (A : Fin d → X → ℤ) (x : X → ℝ) : Stock d := fun i => evaluate (A i) x

structure Valid (M : ℕ) : Prop where
  positive : 1 ≤ M
  equations : Fits M V.L
  outputs : Fits M V.O
  left : Fits M V.left
  right : Fits M V.right
  level : Fits M V.level
  columns : ∀ k, Fits M (V.column k)
  support : Supported V.active V.space
  mem : ∀ k a, liftRow (V.column k a) ∈ V.space
  kills : ∀ j z, z ∈ V.space → evaluate (V.level j) z = 0

def Initialized :=
  ∃ x, RealStrict V.L V.O x ∧ Available V.active (project V.left x) ∧
    Available V.active (project V.right x) ∧ project V.left x - project V.right x ∈ V.space

def Separated (w : X → ℝ) (R : ℝ) :=
  ∃ u, Cut V.O w u ∧ project V.left u = project V.left w ∧ project V.right u = 0 ∧
    ∀ j, |evaluate (V.L j) u - evaluate (V.level j) (project V.left w)| ≤ R

structure Design (w : X → ℝ) (n : Fin s → Fin c → ℝ)
    (z : Fin (s+1) → Stock d) (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  exterior : Approximate V.L V.O w R
  counts : ∀ k a, 0 ≤ n k a
  stocks : ∀ k i, 0 ≤ z k i
  start : ∀ i, |project V.left w i - z 0 i| ≤ R
  finish : ∀ i, |z (Fin.last s) i - project V.right w i| ≤ R
  balances : ∀ k i, |defect z (V.gain n) k i| ≤ R

def allowance (d s M : ℕ) (R : ℝ) := R + driftBound d s M R

end Visits

open Visits in
def VisitAlternative : Prop :=
  ∀ {X J T : Type} [Fintype X] [Fintype J] [Fintype T] {d s c : ℕ}
    (V : Visits X J T d s c) (M : ℕ) (w : X → ℝ) (n : Fin s → Fin c → ℝ)
    (z : Fin (s+1) → Stock d) (R : ℝ),
    V.Valid M → V.Initialized → V.Separated w R → V.Design w n z R →
    let a := Fintype.card (Inputs X d s c)
    let r := Fintype.card (Equations J d s)
    let t := Fintype.card (Outputs T V.active s c)
    let B := dualSize a r t M
    (∃ x, Strict V.equations V.outputs x ∧ Bounded (box (a+t+1) (r+t) M) x) ∨
    ∃ rows, Report (V.interval n z) rows (priceSize r B M)
      (priceReading r t B R (allowance d s M R))

end VASS.Linear.Ordered
