import Statements.DetectingMarks

/-! RD §3. A trial costs one cumulative test plus an allowance
for a call on a proper detecting subset. The first unmarked
interval uses the floor rule and one test for the final visit. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.RD

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer
open Outer.Alphabet Outer.RankSelection Greedy Greedy.Marks

variable {d P : ℕ}

def Queries (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d)) (x : Stock d)
    (a b : ℕ) (m : List (Stock d)) (c j : ℕ) (μ R : ℕ → ℕ) (k n : ℕ) :=
  ∀ p q z, p + Scan.width d (k+z) ≤ q →
    ∃ i l, WindowLeft d p q z i l ∧
      Plan G A T x a b m c j (n*μ (R i)) (μ (R i)) (R l)

structure Rules (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (T : Finset (Fin d)) (B : Thresholds) (U β : ℝ) (P n W g L c r e k : ℕ)
    (μ : ℕ → ℕ) : Prop where
  data : Data G A H T B U β P n W g
  groups : DetectingGroupsAt g
  scene : Scene G A H L
  small : SmallKernel (silentSpace H A.waiting) L
  detects : Detects (silentSpace H A.waiting) T
  range : rankOn H A.waiting + rankOn (silentSpace H A.waiting) T ≤ 2*r
  index : 3 ≤ r
  joint : Joint e c (r-1)
  increasing : Monotone μ
  positive : ∀ h, 1 ≤ μ h
  cap : ∀ h, P+visitCap d P P ≤ μ h
  stored : ∀ h, let X := (L+1)*(L+1)
                selectionCost e 3 1 (X+X*Store.width h) ≤ μ h
  floor : ∀ {a b : ℕ} {x : Stock d} {cs : List (Visit d P)} {R : ℕ → ℕ},
    a ≤ b → Visits G A a (b+1) cs → PoolsAt G A cs → cs.length ≤ n →
    Paid T x (moves cs) → RankFloor (silentSpace H A.waiting) T x (moves cs) (B.high (d+1)/4) →
    mass T x ≤ U → travel T (moves cs) ≤ U → Monotone R →
    Queries G A T x a b (moves cs) c (r-1) μ R k 1
  smaller : ∀ {S : Finset (Fin d)} {a b : ℕ} {x : Stock d} {cs : List (Visit d P)} {R : ℕ → ℕ},
    S ⊂ T → Detects (silentSpace H A.waiting) S →
    a ≤ b → Visits G A a (b+1) cs → PoolsAt G A cs → cs.length ≤ n →
    Paid S x (moves cs) → Monotone R →
    Queries G A S x a b (moves cs) c (r-1) μ R k 1

def DetectingSchedule : Prop :=
  ∀ {d P n W g L c r e k a b : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (T : Finset (Fin d)) (B : Thresholds) (U β : ℝ) (μ R : ℕ → ℕ) (x : Stock d)
    (w : List (View d P)),
    Rules G A H T B U β P n W g L c r e k μ →
    a ≤ b → Segment G A T B U β n a (b+1) x w → Monotone R →
    let N := roundSize d P T.card
    Queries G A T x a b (moves (trail w)) c (r-1) μ R
      (N*(k+1)) (N*(supportSize d n + 2))

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.RD
