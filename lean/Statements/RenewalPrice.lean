import Statements.DonorChoices

/-! Counts at the current level use only dimension, letter
width and the exponent in the immediate ordinary rule. All
other costs use a fixed number of level-three iterations. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer Outer.Alphabet Outer.RankSelection

def RenewalTests : Prop :=
  ∀ s, ∃ g, ∀ (d P k : ℕ), k ≤ d →
    donorWidth d P s (allUnits d P k) ≤ elementary g (d+P)

def RenewalPrice : Prop :=
  ∀ s, ∃ q, ∀ e f w, ∃ h, ∀ {d P L c r : ℕ} (G : List (Arc d)) (A : Chunk d)
    (H : Space d) (Z : Reservation d) (T : Finset (Fin d)) (β : ℝ),
    let V := silentSpace H A.waiting
    Scene G A H L → SmallKernel V L → P ≤ L → Z.width ≤ L+1 →
    rowBound d Z.width ≤ rowBound d P → 2 ≤ rankOn V T →
    rankOn H A.waiting + rankOn V T ≤ 2*r → 3 ≤ r →
    Joint e c (r-1) → LongAt After r c f s → 0 < β →
    ∃ B U J N g t μ, FirstRules G A H Z T B U β P L J N c r e f s g t μ ∧
      donorWidth d P s N ≤ elementary q (d+P) ∧
      ((selectionCost t 3 1 L : ℝ)+2)*(selectionCost w 3 1 L * β) ≤ U ∧
      ∀ u, μ u ≤ selectionCost h 3 1 (L+u) ∧
        (donorSites J N L + (L+1))*μ u ≤ selectionCost h 3 1 (L+u)

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
