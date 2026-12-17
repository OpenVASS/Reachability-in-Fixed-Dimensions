import Statements.MixedTree

/-! Ordinary gaps at an arbitrary rank threshold. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

open Linear

variable {d h : ℕ} {α : Type} {I : Type} [Fintype I]

namespace Tree

def ReadyAt (F : α → Journey d) (r K : ℕ) : Tree d α → Prop
  | .low s => Chain.Ready K s ∧ Chain.above r s = 0
  | .high _ => True
  | .join s t => (s.body F).last = (t.body F).first ∧ ReadyAt F r K s ∧ ReadyAt F r K t

end Tree

structure GapsAt (r : ℕ) (A : Head.Series d h) (F : I → Journey d) (L : ℕ) : Prop where
  pos : 0 < L
  dim : d ≤ L
  count : h ≤ L
  lengths : ∀ j, (A.gap j).size ≤ L
  first : Bounded L (A.gap 0).first
  last : Bounded L (A.gap (Fin.last h)).last
  catalogue : Fintype.card I ≤ L
  ready : ∀ i, Chain.Ready L (.visit (F i)) ∧ cycleRank (F i).graph < r
  low : ∀ j, Listed F L (A.gap j)
  left : ∀ i, (A.gap i.castSucc).last = (A.slot i).start.stock
  right : ∀ i, (A.gap i.succ).first = (A.slot i).finish.stock

end VASS.Ordinary.Raw.Terminal.Mixed
