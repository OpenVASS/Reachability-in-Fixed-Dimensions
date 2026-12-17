import Statements.GroupedPorts
import Proofs.Upper.Minima.Theorem
import Proofs.Upper.Funding.Theorem

namespace VASS.Ordinary.Raw.Grouping

open Chain Linear
variable {d p q r k b L M N B R P Q D : ℕ}
    {x y z X Y Z : Config d} {i j l : Fin d} {s : Stocking d}
    {J K : Journey d} {f : GuardMap d} {A : Model d}

noncomputable section
open scoped Classical

abbrev Vars (A : Model d) := A.X ⊕ Fin d ⊕ Fin d ⊕ Fin d
abbrev Rows (A : Model d) := A.R ⊕ Fin d ⊕ Fin d

def row (A : Model d) (f : GuardMap d) : Rows A → Vars A → ℤ
  | .inl j => Sum.elim (A.row j) 0
  | .inr (.inl i) => Sum.elim (-one (A.left (f.index i)))
      (Sum.elim (Logarithmic.times (f.weight i) i) (Sum.elim 0 (-one i)))
  | .inr (.inr i) => Sum.elim (-one (A.right (f.index i)))
      (Sum.elim 0 (Sum.elim (Logarithmic.times (f.weight i) i) (-one i)))

def wrap (A : Model d) (J : Journey d) (f : GuardMap d) (s : Stocking d) : Model d where
  X := Vars A
  R := Rows A
  finX := inferInstance
  finR := inferInstance
  row := row A f
  old := Sum.elim A.old (Sum.elim J.start.stock (Sum.elim J.finish.stock s))
  left i := .inr (.inl i)
  right i := .inr (.inr (.inl i))

def slack (v : Vars A → ℕ) (i : Fin d) := v (.inr (.inr (.inr i)))

def left (v : Vars A → ℕ) (i : Fin d) := v (.inr (.inl i))

def right (v : Vars A → ℕ) (i : Fin d) := v (.inr (.inr (.inl i)))

theorem usual (v : Vars A → ℕ) (j : A.R) :
    Linear.read (row A f (.inl j)) v = Linear.read (A.row j) (v ∘ Sum.inl) := by
  rw [row,read_pair,read_nil,add_zero]

theorem first (v : Vars A → ℕ) (i : Fin d) :
    Linear.read (row A f (.inr (.inl i))) v = (f.weight i : ℤ)*left v i -
      A.input (v ∘ Sum.inl) (f.index i) - slack v i := by
  rw [row,read_pair,read_neg,read_one,read_pair,read_pair,read_nil,zero_add,
    read_neg,read_one,Logarithmic.read_times]
  dsimp only [left,Model.input,Function.comp_apply,slack]
  ring

theorem last (v : Vars A → ℕ) (i : Fin d) :
    Linear.read (row A f (.inr (.inr i))) v = (f.weight i : ℤ)*right v i -
      A.output (v ∘ Sum.inl) (f.index i) - slack v i := by
  rw [row,read_pair,read_neg,read_one,read_pair,read_nil,zero_add,read_pair,
    read_neg,read_one,Logarithmic.read_times]
  dsimp only [right,Model.output,Function.comp_apply,slack]
  ring

end
end VASS.Ordinary.Raw.Grouping
