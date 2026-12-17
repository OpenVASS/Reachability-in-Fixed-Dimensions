import Statements.StockBases

/-! HR §3.3. Each invocation with o+1 tests uses the same
bounds on letters and local graphs in the smaller calls.
The size of the word itself can grow from L to nextSize N L. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer
open Outer.Alphabet Outer.RankSelection

variable {d : ℕ}

structure StockRules (r c e w t m B f : ℕ) : Prop where
  index : 3 ≤ r
  inherited : Reservation.Inherited e c (r-1)
  guard : GuardAt w
  bases : ∃ b h, b ≤ B ∧ h ≤ f ∧ BaseAt r c h b ∧ QuietExit r c h b w t
  costs : ∀ d L P, d ≤ L → P ≤ L → ∀ h,
    1 ≤ selectionCost f 3 1 (L+h) ∧ P+visitCap d P P ≤ selectionCost f 3 1 (L+h) ∧
    selectionCost e 3 1 (expanded L + expanded L * Store.width h) ≤ selectionCost f 3 1 (L+h)
  pieces : ∃ v u s h g, OptimizeAt m t v ∧ LongAt After r c u s ∧ FloorAt r c h g v ∧
    u ≤ f ∧ h ≤ f ∧ ∀ d P D W, d ≤ D → P ≤ D → W ≤ D+1 →
      elementary s (d+P) ≤ selectionCost B 3 1 D ∧
      elementary g (d+P+W) ≤ selectionCost B 3 1 D

def StockInduction : Prop :=
  ∀ {d P D L r c e w t m B f o Y : ℕ} (G : List (Arc d)) (A : Chunk d)
    (H : Space d) (R : ℕ → ℕ),
    StockRules r c e w t m B f →
    let N := selectionCost m 3 1 D
    room N L o ≤ Y → Monotone R →
    RenewalAt G A H P D L r c o (testCount d P N (selectionCost B 3 1 D) o)
      (capacity f Y o) R

def UniformRules : Prop := Optimization →
  ∀ s, ∃ m B, ∀ e u, ∃ f c₀, ∀ r c, 3 ≤ r → c₀ ≤ c →
    Joint e c (r-1) → LongAt After r c u s → ∃ w t, StockRules r c e w t m B f

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
