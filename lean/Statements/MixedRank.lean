import Statements.MixedGapsAt
import Statements.MixedEdit

/-! Initial labels, normal form and one replacement for any threshold on the ordinary ranks. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

open Linear

def FlattenAtRank : Prop :=
  ∀ {d r L K : ℕ} {α : Type} {F : α → Journey d} {t : Tree d α},
    t.ReadyAt F r L → 0 < L → d ≤ L → (t.body F).size ≤ L →
    Bounded L (t.body F).first → Bounded L (t.body F).last → L+1 ≤ K →
    ∃ A : Head.Series d t.items.length, ∃ n, ∃ B : Fin n → Journey d,
      GapsAt r A B K ∧ t.items.length + n ≤ (t.body F).size ∧
      (∀ j, (A.gap j).size ≤ (t.body F).size + 1) ∧
      (∀ i, A.slot i = F (t.items.get i)) ∧
      A.chain.first = (t.body F).first ∧ A.chain.last = (t.body F).last ∧
      ∀ x y k, A.chain.Exec x y k → (t.body F).Exec x y k

namespace Tree

variable {d : ℕ} {α : Type}

structure EditAt (F : α → Journey d) (r : ℕ) (t : Tree d α) (a : α) (u : Tree d α) (M : ℕ)
    (t' : Tree d α) : Prop where
  valid : t'.ReadyAt F r M
  size : (t'.body F).size ≤ (t.body F).size + (u.body F).size
  first : (t'.body F).first = (t.body F).first
  last : (t'.body F).last = (t.body F).last
  project : ∀ x y k, (t'.body F).Exec x y k → (t.body F).Exec x y k
  mem : ∀ x ∈ t'.items, x ∈ t.items ∨ x ∈ u.items
  weight : ∀ w, t'.weight w + w a = t.weight w + u.weight w

structure LiftAt (F : α → Journey d) (Good : α → Prop) (r K : ℕ)
    (s : Chain d) (t : Tree d α) : Prop where
  valid : t.ReadyAt F r K
  first : (t.body F).first = s.first
  last : (t.body F).last = s.last
  project : ∀ x y k, (t.body F).Exec x y k → s.Exec x y k
  good : ∀ a ∈ t.items, Good a

end Tree
end VASS.Ordinary.Raw.Terminal.Mixed
