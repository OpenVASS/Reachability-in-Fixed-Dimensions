import Statements.MixedTree
import Statements.OuterNative

/-! A labelled tree for a chain. The caller supplies the interpretation
of the labels and the invariant for each occurrence. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Tree

variable {d : ℕ} {α : Type}

structure Lift (F : α → Journey d) (Good : α → Prop) (K : ℕ)
    (s : Chain d) (t : Tree d α) : Prop where
  valid : t.Valid F K
  first : (t.body F).first = s.first
  last : (t.body F).last = s.last
  project : ∀ x y k, (t.body F).Exec x y k → s.Exec x y k
  good : ∀ a ∈ t.items, Good a

end VASS.Ordinary.Raw.Terminal.Mixed.Tree
