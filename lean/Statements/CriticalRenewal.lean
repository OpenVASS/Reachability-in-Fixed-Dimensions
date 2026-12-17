import Statements.OffsetFloor

/-! The part of HR still needed after applying the ordinary word
rule, the light cases, and the exact opening argument. The common
scale bounds the stock at every prefix and the travel of the word. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Outer Outer.RankSelection Retain

namespace Plain

def CriticalRank {d : ℕ} (r p : ℕ) (V : Space d) (T : Finset (Fin d)) :=
  p + rankOn V T = 2*r ∧ r < p ∧ 2 ≤ rankOn V T ∧ rankOn V T + 2 ≤ T.card

structure Scale {d : ℕ} (V : Space d) (T : Finset (Fin d)) (x : Stock d)
    (m : List (Stock d)) (b : ℝ) (B : ℕ) : Prop where
  pos : 0 < b
  offset : 0 < gap V T x
  floor : Ledger.Floor T x m b
  kind : RankFloor V T x m b ∨ b = gap V T x
  roof : Roof T x m (B*b)
  bound : travel T m ≤ B*b

def CriticalAt (r c f g w : ℕ) :=
  ∀ {d L a b P : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (Z : Reservation d) (T : Finset (Fin d)) (x : Stock d)
    (cs : List (Visit d P)) (β : ℝ) (R : ℕ → ℕ),
    Scene G A H L →
    let V := silentSpace H A.waiting
    SmallKernel V L → CriticalRank r (rankOn H A.waiting) V T →
    P ≤ L → a ≤ b → Visits G A a (b+1) cs → PoolsAt G A cs → Subcones Z.cone cs →
    cs.length ≤ L+1 → Ledger.Paid T x (moves cs) → Z.Ready G A V T x a b (moves cs) L →
    Scale V T x (moves cs) β (selectionCost w 3 1 L) → Monotone R →
    Z.Choice G A V T x a b (moves cs) c (r-1)
      (fun B => selectionCost f 3 1 (L+B)) R (elementary g (d+P+Z.width)) 1

def CriticalRenewal : Prop :=
  ∀ s, ∃ g, ∀ e w u, ∃ f c₀, ∀ r c, 3 ≤ r → c₀ ≤ c →
    Joint e c (r-1) → LongAt After r c u s → CriticalAt r c f g w

end Plain

end VASS.Ordinary.Raw.Terminal.Redemption

namespace VASS.Ordinary

def EvenFromCritical : Prop :=
  Raw.Terminal.Redemption.Plain.CriticalRenewal →
    EvenBound ∧ SearchBound evenCase floorIndex

end VASS.Ordinary
