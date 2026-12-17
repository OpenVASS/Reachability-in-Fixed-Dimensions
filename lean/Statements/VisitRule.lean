import Statements.Abundance
import Statements.ComponentLevels

/-! A linear description at one slot, or a rank-lowering replacement.
The port variables of a new solution can be varied independently of
the original designation. Thresholds do not enter the linear data. -/

namespace VASS.Ordinary

open Linear.Ordered Linear.Grouping

variable {d : ℕ}

def cycleSpace (G : List (Arc d)) := Submodule.span ℝ (Journey.effects G)

noncomputable def cycleRank (G : List (Arc d)) := dimension (cycleSpace G)

namespace Raw

abbrev Stocking (d : ℕ) := Fin d → ℕ

def Connects (J : Journey d) (x y : Stocking d) (k : ℕ) :=
  ∃ w, Run J.graph (Journey.atStock J.start x) w (Journey.atStock J.finish y) ∧ w.length ≤ k

structure Sheet (d : ℕ) where
  count : ℕ
  column : Fin d → Fin count → ℤ
  offset : Row d
  start : Stocking d
  finish : Stocking d
  left : Finset (Fin d)
  right : Finset (Fin d)

namespace Sheet

variable (P : Sheet d)

def Size (B : ℕ) :=
  P.count ≤ B ∧ Linear.Fits B P.column ∧ (∀ i, (P.offset i).natAbs ≤ B) ∧
    Linear.Bounded B P.start ∧ Linear.Bounded B P.finish

def Equations (x y : Stocking d) (n : Fin P.count → ℕ) :=
  ∀ i, P.start i ≤ x i ∧ P.finish i ≤ y i ∧
    (y i : ℤ) = x i + Linear.read (P.column i) n + P.offset i

def Requested (x y : Stocking d) (n : Fin P.count → ℕ) (T : ℕ) :=
  (∀ i ∈ P.left, T ≤ x i) ∧ (∀ i ∈ P.right, T ≤ y i) ∧ ∀ i, T ≤ n i

structure Describes (J : Journey d) (B T : ℕ) : Prop where
  size : P.Size B
  holds : ∃ n, P.Equations J.start.stock J.finish.stock n ∧
    P.Requested J.start.stock J.finish.stock n T
  restore : ∀ x y n t, 0 < t → P.Equations x y n → P.Requested x y n (t*B) →
    (∀ i, n i ≤ t*t) → Connects J x y (B*t*t)

end Sheet

structure Reduced (J K : Journey d) (L B : ℕ) : Prop where
  run : Run K.graph K.start K.word K.finish
  start : K.start.stock = J.start.stock
  finish : K.finish.stock = J.finish.stock
  length : K.graph.length ≤ B
  updates : BoundUpdates K.graph L
  rank : cycleRank K.graph < cycleRank J.graph
  project : ∀ x y k, Connects K x y k → Connects J x y k

def VisitRule : Prop :=
  ∃ c, ∀ {d : ℕ} (J : Journey d) (L T : ℕ),
    d ≤ L → J.graph.length ≤ L → BoundUpdates J.graph L →
    J.instanceOf.stronglyConnected → Run J.graph J.start J.word J.finish → J.graph ⊆ J.word →
    let B := elementary c L
    (∃ P, Sheet.Describes P J B T) ∨ ∃ K, Reduced J K L ((T+1)*B)

end Raw
end VASS.Ordinary
