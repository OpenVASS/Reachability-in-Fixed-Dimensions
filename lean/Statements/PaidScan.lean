import Statements.OuterSweep

/-! The number of available windows is fixed by the entering data.
The current graph can be much larger. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}

def PaidScan (d r : ℕ) : Prop :=
  ∃ b c g, ∀ {l : ℕ} (F : Journey d) (A : Middle d) (T : Track d l)
    (J W V : Finset (Fin d)) (H : Space d) (L P U : ℕ) (R : ℕ → ℕ) (p q z n : ℕ),
    d ≤ n → P ≤ n → d ≤ L → P ≤ L → l ≤ L+1 → Framed F H L → LocalBound F P →
    Supported J H → Responsive J H → W ⊆ J → V ⊆ J → A.Cut F W V (R p) (R q) U →
    T.Realizes F.graph A.first A.middle A.last H P → 2 ≤ r →
    dimension H ≤ r+4 → Monotone R →
    let k := elementary g n + 1
    p + Scan.width d (k+z) ≤ q →
    let B := elementary b (L+R p)
    B < R q →
    Mixed.Low F J W V B ∨
    ∃ i j, WindowLeft d p q z i j ∧
      HasScan F H J W V T P (selectionCost c r k (L+R i)) (R j)
        (selectionCost c r k (L+R p+U))

end VASS.Ordinary.Raw.Terminal.Outer
