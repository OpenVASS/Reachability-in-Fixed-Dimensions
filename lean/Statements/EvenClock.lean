import Statements.Hardness

/-! A numerical stack for evaluating a hierarchy level given at
run time. The least significant base-b digit of a nonempty stack
is j+1 for a pending application of F j. The loop has already
subtracted one from this code when it enters the body. -/

namespace VASS.Ordinary.EvenMachine

open Numerical

def copies (b v r l : ℕ) := b^l*r + sum (fun i => b^i*v) l

def nextArg (b i n : ℕ) := if i % b = 0 then n+1 else n

def nextStack (b i n : ℕ) :=
  if i % b = 0 then i/b else copies b (i%b) (i/b) (n+1)

/-- At most t iterations from (z,x) to (r,y), always entering
the body with index below M and argument at most Y. -/
inductive Trace (b M Y : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | refl {z x t} : Trace b M Y z x z x t
  | step {i n r y t} : i < M → n ≤ Y →
      Trace b M Y (nextStack b i n) (nextArg b i n) r y t →
      Trace b M Y (i+1) n r y (t+1)

def capacity (k y : ℕ) := (k+2)^((k+1)*(y+1))

def ClockTrace : Prop :=
  ∀ k x, let y := F k x
    Trace (k+2) (capacity k y) y (k+1) x 0 y ((k+1)*(y-x))

end VASS.Ordinary.EvenMachine
