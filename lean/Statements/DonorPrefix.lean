import Statements.SuffixPlan

/-! Ordinary splitting in HR, successful test. The suffix contains
a donor with the same refined letter for every earlier visit. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer Outer.RankSelection Greedy

abbrev Mark (d P : ℕ) := Refined d P (Fee d P)

noncomputable def mark {d P : ℕ} (V : Space d) (y : Stock d) : Visit d P → Mark d P :=
  refineVisit V y fees

/-- Each visit uses at most 2 |T| w + 1 pieces. Each of them gets
one share of size 1/(N+1) and one inherited request of cost X. -/
def DonorPrefix : Prop :=
  ∀ {d P a b L e c j w N X h : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (T : Finset (Fin d)) (x y : Stock d) (cs : List (Visit d P)) (F : Visit d P)
    (ds : List (Visit d P)) (Ω : Finset (Mark d P)) (α : ℝ),
    Joint e c j → Scene G A H L →
    let V := silentSpace H A.waiting
    SmallKernel V L → rankOn H A.waiting + rankOn V T ≤ 2*j+1 →
    T.Nonempty → P ≤ L → x-y ∈ V →
    Visits G A a F.first cs → Visits G A F.first (b+1) (F::ds) →
    Uses (mark V y) Ω cs → Full (mark V y) Ω (F::ds) →
    Ledger.Paid T x (moves cs++moves (F::ds)) →
    0 ≤ α → Ledger.Floor T x (moves cs) α → travel T (moves cs) ≤ (w : ℝ)*α →
    cs.length * (2*T.card*w+1) ≤ N →
    1 ≤ X → P+visitCap d P P ≤ X → selectionCost e 3 1 (L+N) ≤ X →
    AllRaised G A h F.last →
    Plan G A T x a b (moves cs++moves (F::ds)) c j (N*X+(F::ds).length) X h

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
