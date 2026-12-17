import Statements.PairInduction

/-! A scan of a single interval with an elementary number of tests
fixed on entry. The current graph and thresholds may be much larger
than the entry data. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Travel Chain Linear Linear.Ordered Linear.Grouping

def Windows (top : Bool) (r k b c g : ℕ) :=
  ∀ {d a n L U l : ℕ} (P : Journey d → Prop) (e : Entry) (j : Job d)
    (A : Middle d) (T : Track d l) (R : ℕ → ℕ) (p q z : ℕ),
    (top = true → d = r+2) → d ≤ L → d ≤ n → e.Fits L → e.cap ≤ n →
    j.tier ≠ .original → Good top r a P e L j → l ≤ L+1 →
    A.Cut j.visit (j.inlet L) (j.outlet L) (R p) (R q) U →
    T.Realizes j.visit.graph A.first A.middle A.last j.space (j.task e L).component →
    Monotone R → 2 ≤ k →
    let h := elementary g n + 1
    p + Scan.width d (h+z) ≤ q →
    let B := elementary b (L+R p)
    B < R q →
    Low j.visit j.active (j.inlet L) (j.outlet L) B ∨
    ∃ x y, WindowLeft d p q z x y ∧
      HasScan j.visit j.space j.active (j.inlet L) (j.outlet L) T (j.task e L).component
        (selectionCost c k h (L+R x)) (R y) (selectionCost c k h (L+R p+U))

def WindowPass : Prop :=
  ∀ b c g, ∃ a, ∀ top r k, 2 ≤ k → Windows top r k b c g → Paced top r k a

def PairedWindows : Prop :=
  ∃ b c g, ∀ k, 3 ≤ k → Windows false (2*k) k b c g ∧ Windows true (2*k) k b c g

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
