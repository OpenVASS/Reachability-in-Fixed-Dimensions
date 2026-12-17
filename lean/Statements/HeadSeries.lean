import Statements.HeadProgress

/-! A terminal call on any number of full-rank visits separated by
ordinary rank-three gaps. Gaps and visits share the actual adjacent
stocks. Only the two exterior stocks have an input bound. -/

namespace VASS.Ordinary.Raw.Terminal.Head

open Linear

noncomputable section

structure Series (d h : ℕ) where
  gap : Fin (h+1) → Chain d
  slot : Fin h → Journey d

variable {d h : ℕ} {I : Type} [Fintype I]

def Series.chain (A : Series d h) := Lineup.interleave h A.gap A.slot

structure Series.Valid (A : Series d h) (F : I → Journey d) (L : ℕ) : Prop where
  pos : 0 < L
  dim : d ≤ L
  count : h ≤ L
  lengths : ∀ j, (A.gap j).size ≤ L
  first : Bounded L (A.gap 0).first
  last : Bounded L (A.gap (Fin.last h)).last
  catalogue : Fintype.card I ≤ L
  ready : ∀ i, Chain.Ready L (.visit (F i)) ∧ cycleRank (F i).graph ≤ 3
  low : ∀ j, Listed F L (A.gap j)
  high : ∀ i, Chain.Ready L (.visit (A.slot i)) ∧ cycleRank (A.slot i).graph = d
  left : ∀ i, (A.gap i.castSucc).last = (A.slot i).start.stock
  right : ∀ i, (A.gap i.succ).first = (A.slot i).finish.stock

def Changed (F : Journey d) (L K : ℕ) :=
  (∃ s : Chain d, Chain.Ready K s ∧ s.Represents F.graph F.start F.finish ∧
    Chain.above d s = 0 ∧ s.size ≤ 2*K+1) ∨ Into F L K

/-- Each split or price store admits all new stocks through projection.
There is no condition on the magnitudes of the original internal ports. -/
def JointProgress : Prop :=
  ∃ c, ∀ {d h : ℕ} {I : Type} [Fintype I] (A : Series d h) (F : I → Journey d) (L : ℕ),
    A.Valid F L → A.chain.Closed (elementary c L) ∨
      ∃ i, Changed (A.slot i) L (elementary c L)

end
end VASS.Ordinary.Raw.Terminal.Head
