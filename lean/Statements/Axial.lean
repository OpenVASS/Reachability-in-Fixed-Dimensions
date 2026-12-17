import Statements.GuardCuts

/-! Eliminate a proper price and one mixed coordinate from the
cycle space with bounded integer coefficients. At cycle rank at
most three all remaining vectors lie on a common line. -/

namespace VASS.Ordinary.Raw

open Linear.Ordered

variable {d : ℕ}

structure Axis (d : ℕ) where
  scale : ℕ
  stride : Row d
  fee : Row d

namespace Axis

def part (A : Axis d) (p : Price d) (i : Fin d) (z : Row d) : Row d :=
  fun j => (A.scale : ℤ)*z j - A.stride j*z i - A.fee j*pairing p.row z

structure Valid (A : Axis d) (G : List (Arc d)) (p : Price d) (i : Fin d) (B : ℕ) : Prop where
  pos : 0 < A.scale
  size : A.scale ≤ B
  stride : ∀ j, (A.stride j).natAbs ≤ B
  fee : ∀ j, (A.fee j).natAbs ≤ B
  simple : ∀ c, SimpleCycle G c → ∀ j, (A.part p i (effect c) j).natAbs ≤ B
  along : ∀ z, liftRow z ∈ cycleSpace G →
    liftRow (A.part p i z) ∈ cycleSpace G ∧ pairing p.row (A.part p i z) = 0 ∧ A.part p i z i = 0
  parallel : ∀ x y, liftRow x ∈ cycleSpace G → liftRow y ∈ cycleSpace G →
    ∀ j l, A.part p i x j * A.part p i y l = A.part p i y j * A.part p i x l

end Axis

def AxisRule : Prop :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (p : Price d) (i : Fin d) (L : ℕ),
    d ≤ L → G.length ≤ L → BoundUpdates G L → cycleRank G ≤ 3 →
    p.Proper G → p.Small L → BothSigns G i →
    ∃ A : Axis d, A.Valid G p i (elementary c L)

end VASS.Ordinary.Raw
