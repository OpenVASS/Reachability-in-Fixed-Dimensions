import Statements.ActualLedger
import Statements.StockShare

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

/-- A uniform increase of the paid error puts the opening in the silent space.
All coordinate restrictions then have zero distance to its projection. -/
def ShiftOpening : Prop :=
  ∀ b e : ℕ, ∃ f : ℕ, ∀ {d P r k L s h U : ℕ}
    (G : List (Arc d)) (H : Space d) (J : Finset (Fin d)) (C : Chunk d),
    d ≤ L → s ≤ U → P ≤ L → G.length ≤ L → cycleSpace G ≤ H →
    Outer.Late G H J C P (elementary b (L+s)) r k L s h U →
    ∃ z ∈ silentSpace H C.waiting,
       (∀ i ∈ J \ C.waiting, Outer.opening C (elementary e (L+U)) i ≤ z i ∧
          z i ≤ Outer.opening C (elementary f (L+U)) i) ∧
       ∀ T, gap (silentSpace H C.waiting) T z = 0

end VASS.Ordinary.Raw.Terminal.Redemption
