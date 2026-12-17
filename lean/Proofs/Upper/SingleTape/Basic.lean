import Statements.Tape
import Mathlib.Data.Fintype.Basic

/-! A binary tape viewed from a movable head. A block enters in a
fixed state and can exit with a value after a positive number of
moves. Each transition reads, writes and moves by exactly one cell. -/

namespace VASS.SingleTape

abbrev Side := ℕ → Bool

def push (b : Bool) (s : Side) : Side
  | 0 => b
  | i+1 => s i

def pop (s : Side) : Side := fun i => s (i+1)

def blank : Side := fun _ => false

def cells : Word → Side
  | [] => blank
  | b :: w => push b (cells w)

structure Strip where
  left : Side
  right : Side

def Strip.move (x : Strip) (b right : Bool) : Strip :=
  if right then ⟨push b x.left, pop x.right⟩
  else ⟨pop x.left, push (x.left 0) (push b (pop x.right))⟩

structure Block (S A : Type) where
  start : S
  transition : S → Bool → (S ⊕ A) × Bool × Bool

variable {S A : Type}

inductive Path (p : Block S A) : ℕ → S ⊕ A → Strip → S ⊕ A → Strip → Prop
  | refl {s x} : Path p 0 s x s x
  | one {s x t b r} (h : p.transition s (x.right 0) = (t,b,r)) :
      Path p 1 (.inl s) x t (x.move b r)
  | seq {n m s x t y u z} : Path p n s x t y → Path p m t y u z →
      Path p (n+m) s x u z
  | more {n m s x t y} : Path p n s x t y → n ≤ m → Path p m s x t y

def Executes (p : Block S A) (n : ℕ) (x : Strip) (a : A) (y : Strip) :=
  Path p n (.inl p.start) x (.inr a) y

def input (j : ℕ) (w : Word) : Side :=
  cells (List.replicate j true ++ [false] ++ inputBits w ++ [true])

end VASS.SingleTape
