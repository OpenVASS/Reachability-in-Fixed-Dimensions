import Statements.NestedReply

/-! A single job supplies its scan at the local size and peak height
chosen by the joint lower calls. The error only sees the original ceiling. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Travel Chain Linear Linear.Ordered Linear.Grouping

def NestedScan (top : Bool) (r k b c g : ℕ) :=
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
      let M := selectionCost c k h (L+R x)
      NestedWindows d c (k-1) (M*M) M (R y) (fun N t =>
        HasScan j.visit j.space j.active (j.inlet L) (j.outlet L) T (j.task e L).component
          N t (selectionCost c k h (L+R p+U)))

def ScanPairs (D : ℕ → Prop) :=
  ∃ b c g, ∀ k, 3 ≤ k → D k → ∀ top, NestedScan top (2*k) k b c g

def ScanThree := ScanPairs (fun r => r = 3)

def ScanAll := ScanPairs (fun _ => True)

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
