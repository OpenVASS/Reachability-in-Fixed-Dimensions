import Proofs.Upper.SingleTape.Basic

/-! A jump writes the current cell and takes one step, then passes
over a fixed number of cells without changing their contents. -/

namespace VASS.SingleTape

def slide (x : Strip) (right : Bool) : ℕ → Strip
  | 0 => x
  | n+1 => slide (x.move (x.right 0) right) right n

structure Jump (S A : Type) where
  start : S
  transition : S → Bool → (S ⊕ A) × Bool × Bool × ℕ

variable {S A : Type}

inductive Route (p : Jump S A) : ℕ → S ⊕ A → Strip → S ⊕ A → Strip → Prop
  | refl {s x} : Route p 0 s x s x
  | one {s x t b r n} (h : p.transition s (x.right 0) = (t,b,r,n)) :
      Route p (n+1) (.inl s) x t (slide (x.move b r) r n)
  | seq {n m s x t y u z} : Route p n s x t y → Route p m t y u z →
      Route p (n+m) s x u z
  | more {n m s x t y} : Route p n s x t y → n ≤ m → Route p m s x t y

def Jump.Bounded (p : Jump S A) (N : ℕ) :=
  ∀ s b, (p.transition s b).2.2.2 ≤ N

def Travels (p : Jump S A) (n : ℕ) (x : Strip) (a : A) (y : Strip) :=
  Route p n (.inl p.start) x (.inr a) y

end VASS.SingleTape
