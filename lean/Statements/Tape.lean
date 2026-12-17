import Statements.Hierarchy

/-!
A deterministic two-way infinite binary tape with blank zero. Each side
of the head is represented nearest cell first. Lists end in implicit
blanks, and the head cell is at the front of the right list. The input
starts with its length in unary and a one. After the data there is a
final one. A halted state is absorbing.
-/

namespace VASS

structure TapeMachine (q : ℕ) where
  start : Fin q
  halt : Fin q → Option Bool
  /-- Read a bit, then return the new state, bit to write, and whether
  to move to the right. -/
  transition : Fin q → Bool → Fin q × Bool × Bool

namespace TapeMachine

variable {q : ℕ}

abbrev Config (q : ℕ) := Fin q × Word × Word

def initial (M : TapeMachine q) (w : Word) : Config q :=
  (M.start,[],inputBits w ++ [true])

def next (M : TapeMachine q) (x : Config q) : Config q :=
  match M.halt x.1 with
  | some _ => x
  | none =>
    let (p,b,right) := M.transition x.1 (x.2.2.headD false)
    if right then (p,b::x.2.1,x.2.2.tail)
    else (p,x.2.1.tail,x.2.1.headD false :: b :: x.2.2.tail)

def answers (M : TapeMachine q) (w : Word) (t : ℕ) (b : Bool) : Prop :=
  M.halt ((M.next^[t] (M.initial w)).1) = some b

end TapeMachine

def TapeTime (k : ℕ) (L : Word → Prop) : Prop :=
  ∃ (q c : ℕ) (M : TapeMachine q), ∀ w,
    ∃ b, M.answers w (F k (pad k c w.length)) b ∧ (L w ↔ b = true)

end VASS
