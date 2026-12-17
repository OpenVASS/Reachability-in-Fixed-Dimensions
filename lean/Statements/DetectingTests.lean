import Statements.FloorRenewal

/-! RD §3 at the first call. A projection can determine all
physical changes even when some of the omitted coordinates
are active. At such a projection every exchange cancels. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.RD

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer Outer.RankSelection

variable {d : ℕ}

def Detects (V : Space d) (T : Finset (Fin d)) := Determines V T Finset.univ

def DetectingTests : Prop :=
  ∀ {d c j k L a b h : ℕ} (G : List (Arc d)) (A : Chunk d) (Z : Reservation d)
    (V : Space d) (T R : Finset (Fin d)) (x : Stock d) (m : List (Stock d)),
    Detects V T → R ⊆ T → rankOn V R = rankOn V T →
    Detects V R ∧
      (Z.Plan G A V R x a b m c j k L h → Plan G A R x a b m c j k L h) ∧
      (∀ v ∈ V, (∀ i ∈ R, v i = 0) → v = 0)

def DetectingFloor : Prop :=
  ∀ s, ∃ g, ∀ e w u, ∃ f, ∀ r c, 3 ≤ r →
    Joint e c (r-1) → LongAt After r c u s →
    ∀ {d L a b P : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
      (T : Finset (Fin d)) (x : Stock d) (cs : List (Visit d P)) (β : ℝ) (R : ℕ → ℕ),
    Scene G A H L →
    let V := silentSpace H A.waiting
    SmallKernel V L → Detects V T → 2 ≤ rankOn V T →
    rankOn H A.waiting + rankOn V T ≤ 2*r →
    P ≤ L → a ≤ b → Visits G A a (b+1) cs → PoolsAt G A cs →
    cs.length ≤ L+1 → Paid T x (moves cs) →
    0 < β → RankFloor V T x (moves cs) β →
    mass T x ≤ selectionCost w 3 1 L * β → travel T (moves cs) ≤ selectionCost w 3 1 L * β →
    Monotone R → ∀ p q z, p + Scan.width d (elementary g (d+P)+z) ≤ q →
    ∃ i l, WindowLeft d p q z i l ∧
      let M := selectionCost f 3 1 (L+R i)
      Plan G A T x a b (moves cs) c (r-1) M M (R l)

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.RD
