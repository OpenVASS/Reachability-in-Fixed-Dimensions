import Statements.StockCredit
import Statements.RetainStock

/-! A payment at the end of an actual visit. The visit budget supplies the
draws, while every returned movement belongs to its pool cone. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger

def VisitCredit : Prop :=
  ∀ {d L M T k : ℕ} (G : List (Arc d)) (A : Chunk d) (C : Visit d L)
    (H : Space d) (D : Finset (Fin d)) (x y c : Stock d) (α : ℝ)
    (p u v : List (Stock d)) (ts : List (Site d)),
    C.Valid G A → AllRaised G A T C.last → L + visitCap d L L ≤ M →
    AtPeaks G A M T k C.last ts →
    Clients H D x p (ts.map Site.move) c α u v →
    Retain.Budget C.letter C.moves u → (∀ z ∈ v, C.letter.admits z) →
    (∀ i ∈ D, (x+c) i ≤ y i) → (∀ i ∈ D, 0 ≤ (y+(p++C.moves).sum) i) →
    ∃ Y, AtPeaks G A M T k C.last (ts++[Y]) ∧
      Paid D y ((ts++[Y]).map Site.move) ∧
      Preserves (p++C.moves) ((ts++[Y]).map Site.move)

end VASS.Ordinary.Raw.Terminal.Redemption
