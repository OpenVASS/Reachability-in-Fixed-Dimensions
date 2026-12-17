import Statements.Line

/-! The line case needed inside a stored planar graph.
The bound is polynomial in its unary data, even for paths
crossing different components. -/

namespace VASS.Ordinary.Raw.Line

def middleSize (L : ℕ) := (L+1)*(L+1) + (2*(L*L)+1)*(L*L)*L + L

def lineSize (L : ℕ) :=
  let s := L*(L*(L*middleSize L))
  s + middleSize L + s

def PolynomialLine : Prop :=
  ∀ {d : ℕ} (G w : List (Arc d)) (x y : Config d) (L : ℕ),
    d ≤ L → G.length ≤ L → BoundUpdates G L → cycleRank G ≤ 1 → Run G x w y →
    ∃ u c v n, shape G x.pc y.pc (lineSize L) u c v ∧ Run G x (u ++ copies c n ++ v) y

end VASS.Ordinary.Raw.Line
