import Statements.DetectingDivision

/-! RD §3. Use one alphabet induction before each call on a
smaller detecting projection. The simultaneous requirement on
the number of entering visits stays unchanged. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.RD

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer
open Outer.Alphabet Outer.RankSelection Greedy Greedy.Marks

noncomputable def tests (d P k : ℕ) :=
  testCost d (roundSize d P d*(k+1)) (Fintype.card (Letter d P))

noncomputable def sites (d P L : ℕ) :=
  (L+1)*(roundSize d P d * (supportSize d (L+1)+2))

def DetectingStep : Prop :=
  ∀ s, ∃ g, ∀ e u, ∃ f, ∀ r c, 3 ≤ r → Joint e c (r-1) → LongAt After r c u s →
  ∀ {d P L k a b : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (T : Finset (Fin d)) (x : Stock d) (cs : List (Visit d P)) (μ R : ℕ → ℕ),
    Scene G A H L →
    let V := silentSpace H A.waiting
    SmallKernel V L → Detects V T → 2 ≤ rankOn V T →
    rankOn H A.waiting + rankOn V T ≤ 2*r → P ≤ L →
    elementary g (d+P) ≤ k → Monotone μ → (∀ h, selectionCost f 3 1 (L+h) ≤ μ h) →
    Smaller G A H T P L c r k μ →
    a ≤ b → Visits G A a (b+1) cs → PoolsAt G A cs → cs.length ≤ L+1 →
    Paid T x (moves cs) → Monotone R →
    Queries G A T x a b (moves cs) c (r-1) (fun h => sites d P L * μ h) R (tests d P k) 1

noncomputable def testsAt (d P g : ℕ) : ℕ → ℕ
  | 0 => elementary g (d+P)
  | n+1 => tests d P (testsAt d P g n)

def DetectingInduction : Prop :=
  ∀ s, ∃ g, ∀ e u, ∃ f, ∀ r c, 3 ≤ r → Joint e c (r-1) → LongAt After r c u s →
  ∀ {d P L n a b : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (T : Finset (Fin d)) (x : Stock d) (cs : List (Visit d P)) (R : ℕ → ℕ),
    Scene G A H L →
    let V := silentSpace H A.waiting
    SmallKernel V L → Detects V T → 2 ≤ rankOn V T → T.card ≤ n →
    rankOn H A.waiting + rankOn V T ≤ 2*r → P ≤ L →
    a ≤ b → Visits G A a (b+1) cs → PoolsAt G A cs → cs.length ≤ L+1 →
    Paid T x (moves cs) → Monotone R →
    Queries G A T x a b (moves cs) c (r-1)
      (fun h => sites d P L ^ n * selectionCost f 3 1 (L+h)) R (testsAt d P g n) 1

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.RD
