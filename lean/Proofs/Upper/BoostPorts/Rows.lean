import Statements.BoostPorts
import Proofs.Upper.PortLength.Theorem

namespace VASS.Ordinary.Raw.Boost

open Chain Linear Journey
variable {d M R P Q D n : ℕ}
    {x y : Config d} {i j l : Fin d} {s : Stocking d}
    {J : Journey d} {f g : Row d} {b : ℤ} {A : Model d}

noncomputable section
open scoped Classical

abbrev Vars (A : Model d) := A.X ⊕ Fin d ⊕ Fin d ⊕ Unit
abbrev Rows (A : Model d) := A.R ⊕ Fin d ⊕ Fin d

def extra (i j : Fin d) : Unit → ℤ := if j = i then one () else 0

def row (A : Model d) (i : Fin d) : Rows A → Vars A → ℤ
  | .inl k => Sum.elim (A.row k) 0
  | .inr (.inl j) => Sum.elim (-one (A.left j)) (Sum.elim (one j) (Sum.elim 0 (extra i j)))
  | .inr (.inr j) => Sum.elim (-one (A.right j)) (Sum.elim 0 (Sum.elim (one j) (extra i j)))

def wrap (A : Model d) (J : Journey d) (i : Fin d) (n : ℕ) : Model d where
  X := Vars A
  R := Rows A
  finX := inferInstance
  finR := inferInstance
  row := row A i
  old := Sum.elim A.old (Sum.elim J.start.stock (Sum.elim J.finish.stock (fun _ => n)))
  left j := .inr (.inl j)
  right j := .inr (.inr (.inl j))

def slack (v : Vars A → ℕ) := v (.inr (.inr (.inr ())))

def left (v : Vars A → ℕ) (j : Fin d) := v (.inr (.inl j))

def right (v : Vars A → ℕ) (j : Fin d) := v (.inr (.inr (.inl j)))

theorem read_extra (v : Unit → ℕ) :
    Linear.read (extra i j) v = ((if j = i then v () else 0 : ℕ) : ℤ) := by
  unfold extra
  split
  · rw [read_one]
  · rw [read_nil,Nat.cast_zero]

theorem usual (v : Vars A → ℕ) (k : A.R) :
    Linear.read (row A i (.inl k)) v = Linear.read (A.row k) (v ∘ Sum.inl) := by
  rw [row,read_pair,read_nil,add_zero]

theorem first (v : Vars A → ℕ) (x : Config d) (j : Fin d) :
    Linear.read (row A i (.inr (.inl j))) v =
      ((boost (atStock x (left v)) i (slack v)).stock j : ℤ) -
        A.input (v ∘ Sum.inl) j := by
  rw [row,read_pair,read_neg,read_one,read_pair,read_pair,read_nil,zero_add,
    read_extra,read_one]
  dsimp only [left,Model.input,Function.comp_apply,slack,boost,atStock]
  rw [Nat.cast_add];ring

theorem last (v : Vars A → ℕ) (y : Config d) (j : Fin d) :
    Linear.read (row A i (.inr (.inr j))) v =
      ((boost (atStock y (right v)) i (slack v)).stock j : ℤ) -
        A.output (v ∘ Sum.inl) j := by
  rw [row,read_pair,read_neg,read_one,read_pair,read_nil,zero_add,read_pair,read_extra,read_one]
  dsimp only [right,Model.output,Function.comp_apply,slack,boost,atStock]
  rw [Nat.cast_add];ring

def test (A : Model d) (f g : Row d) (_ : Unit) : Vars A → ℤ :=
  Sum.elim 0 (Sum.elim f (Sum.elim g 0))

theorem read_test (v : Vars A → ℕ) (k : Unit) :
    Linear.read (test A f g k) v = Linear.read f (left v) + Linear.read g (right v) := by
  rw [test,read_pair,read_nil,zero_add,read_pair,read_pair,read_nil,add_zero]
  rfl

end
end VASS.Ordinary.Raw.Boost
