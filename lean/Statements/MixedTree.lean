import Statements.HeadSeries

/-! A marked chain keeps the order and multiplicity of the
intervals that still require a joint call. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

inductive Tree (d : ℕ) (α : Type)
  | low (s : Chain d)
  | high (a : α)
  | join (s t : Tree d α)

namespace Tree

variable {d : ℕ} {α : Type}

def body (F : α → Journey d) : Tree d α → Chain d
  | .low s => s
  | .high a => .visit (F a)
  | .join s t => (body F s).join (body F t)

def items : Tree d α → List α
  | .low _ => []
  | .high a => [a]
  | .join s t => items s ++ items t

def Valid (F : α → Journey d) (L : ℕ) : Tree d α → Prop
  | .low s => Chain.Ready L s ∧ Chain.above 4 s = 0
  | .high _ => True
  | .join s t => (s.body F).last = (t.body F).first ∧ Valid F L s ∧ Valid F L t

end Tree
end VASS.Ordinary.Raw.Terminal.Mixed
