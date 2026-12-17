import Statements.OuterLetters

/-! A pair of actual sweeps either gives a low external stock, produces
a scan in the usual window, or isolates an unpaid last chunk on one side. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}

def SweepAt (b a c : ℕ) : Prop :=
  ∀ {d l : ℕ} (F : Journey d) (A : Middle d) (T : Track d l)
    (J W V : Finset (Fin d)) (H : Space d) (L P U : ℕ) (R : ℕ → ℕ) (p q z r k : ℕ),
    d ≤ L → P ≤ L → l ≤ L+1 → Framed F H L → LocalBound F P →
    Supported J H → Responsive J H → W ⊆ J → V ⊆ J → A.Cut F W V (R p) (R q) U →
    T.Realizes F.graph A.first A.middle A.last H P → 2 ≤ r → 1 ≤ k →
    dimension H ≤ r+4 → Monotone R → p + Scan.width d (scanCost d + z) ≤ q →
    let B := elementary b (L+R p)
    B < R q →
    Mixed.Low F J W V B ∨
    OpenEnd F.graph H J A.left P B a r k L (R p) (R q) U ∨
    OpenEnd (back F.graph) H J A.right P B a r k L (R p) (R q) U ∨
    ∃ i j, WindowLeft d p q z i j ∧
      HasScan F H J W V T P (selectionCost c r k (L+R i)) (R j)
        (selectionCost c r k (L+R p+U))

def FramedScan : Prop := ∃ b a c, SweepAt b a c

/-- Fix the threshold constant first. A subsequent local estimate can then
choose the minimum cost for the exceptional chunk. -/
def FramedScanAt : Prop := ∃ b, ∀ a₀, ∃ a c, a₀ ≤ a ∧ SweepAt b a c

end VASS.Ordinary.Raw.Terminal.Outer
