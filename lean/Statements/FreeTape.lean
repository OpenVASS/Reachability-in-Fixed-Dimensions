import Statements.MovingStrip
import Statements.IntervalCut

/-! A sequence of powers between the endpoint controls. A position
consists of one fixed part and a variable number of copies of a
free cycle. The strides have a common unit on both work stocks.
The lifting condition tests clipped readings at the cuts. -/

namespace VASS.Ordinary.Raw.Reward.Layers

open Finset Journey

variable {d : ℕ}

structure Tape (d : ℕ) where
  length : ℕ
  base : ℕ → Row d
  step : ℕ → Row d
  sign : ℕ → ℤ
  old : ℕ → ℕ

namespace Tape

def fixed (A : Tape d) (k : ℕ) (i : Fin d) := ∑ t ∈ range k, A.base t i

def read (A : Tape d) (X : Stocking d) (m : ℕ → ℕ) (k : ℕ) (i : Fin d) : ℤ :=
  X i + A.fixed k i + score (fun t => A.step t i) m k

def Sufficient (A : Tape d) (x : Config d) (L : ℕ) (X : Stocking d) (m : ℕ → ℕ) :=
  ∀ k ≤ A.length, ∀ i, min (L : ℤ) (A.read x.stock A.old k i) ≤ A.read X m k i

structure Valid (A : Tape d) (G : List (Arc d)) (π : Price d) (i j : Fin d)
    (p q L : ℕ) (x y : Config d) : Prop where
  literals : ∀ t < A.length, ∀ l, (A.base t l).natAbs ≤ L
  increment : ∀ t < A.length, ∀ l, (A.step t l).natAbs ≤ L
  free : ∀ t < A.length, ∃ b w, Walk (unpaid π G) b w b ∧ effect w = A.step t
  direction : Steps A.length A.sign
  first : ∀ t < A.length, A.step t i = (p : ℤ)*A.sign t
  second : ∀ t < A.length, A.step t j = -(q : ℤ)*A.sign t
  legal : ∀ k ≤ A.length, ∀ l, 0 ≤ A.read x.stock A.old k l
  finish : ∀ l, A.read x.stock A.old A.length l = y.stock l
  restore : ∀ (X Y : Stocking d) m, A.Sufficient x L X m →
    (∀ l, A.read X m A.length l = Y l) →
    ∃ w, Run G (atStock x X) w (atStock y Y)

end Tape

def FreeTape : Prop :=
  ∃ a, ∀ {d : ℕ} (G : List (Arc d)) (π : Price d) (i j : Fin d) (L : ℕ)
    (x y : Config d) (w : List (Arc d)), 0 < L → d ≤ L → G.length ≤ L →
    BoundUpdates G L → cycleRank G ≤ 3 → π.Proper G → Opposite G π i j L →
    Run G x w y → let K := elementary a L
    ∃ (p q : ℕ) (A : Tape d), 0 < p ∧ p ≤ K ∧ 0 < q ∧ q ≤ K ∧
      A.length ≤ (π.total x y+1)*K ∧ A.Valid G π i j p q K x y

end VASS.Ordinary.Raw.Reward.Layers
