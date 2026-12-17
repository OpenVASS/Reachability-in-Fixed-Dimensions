import Statements.DetectingSchedule

/-! RD §3 at a quiet word. Scales can depend on the scene.
Only the number of outer tests has to remain independent
of the scene size. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.RD

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer
open Outer.Alphabet Outer.RankSelection Greedy Greedy.Marks

variable {d : ℕ}

def Smaller (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (T : Finset (Fin d)) (P L c r k : ℕ) (μ : ℕ → ℕ) :=
  ∀ {S : Finset (Fin d)} {a b : ℕ} {x : Stock d} {cs : List (Visit d P)} {R : ℕ → ℕ},
    S ⊂ T → Detects (silentSpace H A.waiting) S →
    a ≤ b → Visits G A a (b+1) cs → PoolsAt G A cs → cs.length ≤ L+1 →
    Paid S x (moves cs) → Monotone R →
    Queries G A S x a b (moves cs) c (r-1) μ R k 1

def DetectingDivision : Prop :=
  ∀ s, ∃ g, ∀ e w u, ∃ f, ∀ r c, 3 ≤ r → Joint e c (r-1) → LongAt After r c u s →
  ∀ {d P L k a b : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (T : Finset (Fin d)) (x : Stock d) (cs : List (Visit d P)) (α : ℝ) (μ R : ℕ → ℕ),
    Scene G A H L →
    let V := silentSpace H A.waiting
    SmallKernel V L → Detects V T → 2 ≤ rankOn V T →
    rankOn H A.waiting + rankOn V T ≤ 2*r → P ≤ L →
    elementary g (d+P) ≤ k → Monotone μ → (∀ h, selectionCost f 3 1 (L+h) ≤ μ h) →
    Smaller G A H T P L c r k μ →
    a ≤ b → b ≤ A.word.length → Visits G A a (b+1) cs → PoolsAt G A cs →
    cs.length ≤ L+1 → Paid T x (moves cs) →
    0 ≤ α → Ledger.Floor T x (moves cs) α → travel T (moves cs) ≤ selectionCost w 3 1 L * α →
    Monotone R →
    let N := roundSize d P T.card
    Queries G A T x a b (moves cs) c (r-1) μ R (N*(k+1)) (N*(supportSize d (L+1)+2))

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.RD
