import Statements.SelectionPart
import Statements.RunScan
import Statements.CarryBands

/-! The height choices shared by inherited selection problems. A
request concerns the final local bound and the final available peak
height. Each level can reserve a smaller window for other requests. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

def Stable (P : ℕ → ℕ → Prop) :=
  ∀ {M h M' h'}, M ≤ M' → h' ≤ h → P M h → P M' h'

/-- At index one and below the given allowance must suffice.
At index r+2 an arbitrary monotone scale below h is supplied.
The test count k is fixed before this scale is supplied. Both
next allowances can use only the selected lower height. -/
def NestedWindows (d c : ℕ) : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Prop) → Prop
  | 0, _, L, h, P => P L h
  | 1, _, L, h, P => P L h
  | r+2, k, L, h, P =>
    ∀ (R : ℕ → ℕ) (p q z : ℕ), Monotone R → R q ≤ h →
      p + Scan.width d (k+z) ≤ q →
      ∃ u v, WindowLeft d p q z u v ∧
        let M := selectionCost c (r+2) 1 (L+R u)
        NestedWindows d c (r+1) (k*M) M (R v) P

/-- Two requests of equal depth share every later choice. -/
def ShareWindows : Prop :=
  ∀ {d c r k l L h : ℕ} (P Q : ℕ → ℕ → Prop),
    Stable P →
    NestedWindows d c r k L h P → NestedWindows d c r l L h Q →
    NestedWindows d c r (k+l) L h (fun M H => P M H ∧ Q M H)

/-- Realize a whole chain of nested tests with any fixed elementary
reserve after the last choice. The threshold is uniform in depth. -/
def RealizeWindows : Prop :=
  ∀ b c, ∃ t, ∀ {d r k L : ℕ} (P : ℕ → ℕ → Prop),
    2 ≤ r → d ≤ L → k ≤ L*L → t ≤ L → Stable P →
    NestedWindows d c r k L (twoCalls (r+1) L) P →
    ∃ M, L ≤ M ∧ elementary b M ≤ twoCalls (r+1) L ∧ P M (elementary b M)

end VASS.Ordinary.Raw.Terminal
