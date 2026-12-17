import Statements.MixedTree
import Statements.MixedRoute

/-! Normal form for the joint call on marked intervals and ordinary gaps. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

open Linear

def FlattenAt : Prop :=
  ∀ {d L K : ℕ} {α : Type} {F : α → Journey d} {t : Tree d α},
    t.Valid F L → 0 < L → d ≤ L → (t.body F).size ≤ L →
    Bounded L (t.body F).first → Bounded L (t.body F).last → L+1 ≤ K →
    ∃ A : Head.Series d t.items.length, ∃ n, ∃ B : Fin n → Journey d,
      Gaps A B K ∧ t.items.length + n ≤ (t.body F).size ∧
      (∀ j, (A.gap j).size ≤ (t.body F).size + 1) ∧
      (∀ i, A.slot i = F (t.items.get i)) ∧
      A.chain.first = (t.body F).first ∧ A.chain.last = (t.body F).last ∧
      ∀ x y k, A.chain.Exec x y k → (t.body F).Exec x y k

end VASS.Ordinary.Raw.Terminal.Mixed
