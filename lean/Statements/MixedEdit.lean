import Statements.MixedTree

/-! Replacing a single occurrence of a marked interval. The weight identity
can be used with a different weight function at every step. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Tree

variable {d : ℕ} {α : Type}

def weight (w : α → ℕ) (t : Tree d α) := (t.items.map w).sum

structure Edit (F : α → Journey d) (t : Tree d α) (a : α) (u : Tree d α) (M : ℕ)
    (t' : Tree d α) : Prop where
  valid : t'.Valid F M
  size : (t'.body F).size ≤ (t.body F).size + (u.body F).size
  first : (t'.body F).first = (t.body F).first
  last : (t'.body F).last = (t.body F).last
  project : ∀ x y k, (t'.body F).Exec x y k → (t.body F).Exec x y k
  mem : ∀ x ∈ t'.items, x ∈ t.items ∨ x ∈ u.items
  weight : ∀ w, t'.weight w + w a = t.weight w + u.weight w

end VASS.Ordinary.Raw.Terminal.Mixed.Tree
