import Statements.Upper

/-!
Numerical part of Sections 3–4 of the even-dimensional manuscript.
Three nested counts stand for outer changes, band steps and inner
changes. Each is bounded in the size on entry to this level. The
intermediate sizes, and the arguments of lower calls, can grow.
-/

namespace VASS.Budget

open Ordinary

abbrev Estimate := ℕ → ℕ → Prop

/-- At most n consecutive updates of a numerical bound. -/
inductive Rounds (R : Estimate) : ℕ → Estimate
  | done {n x} : Rounds R n x x
  | step {n x y z} : R x y → Rounds R n y z → Rounds R (n+1) x z

def loops (R : Estimate) (n : ℕ) : Estimate :=
  Rounds (Rounds (Rounds R n) n) n

/-- One joint lower call, with local work before and after it. -/
def round (localBound : ℕ → ℕ) (lower : Estimate) (x y : ℕ) :=
  ∃ u v, u ≤ localBound x ∧ lower u v ∧ y ≤ localBound v

def block (b x : ℕ) := (F 3)^[b] x

/-- Internal level two can precompute prices at cost A, a fixed
iteration of F₃ on entry. Within the loops only elementary functions
of A and the current data are allowed at that level. -/
def internal (b : ℕ) : ℕ → Estimate
  | 0 => fun x y => y ≤ x
  | 1 => fun x y => y ≤ elementary b x
  | 2 => fun x y =>
    let A := block b x
    let N := elementary b A
    loops (round (fun z => elementary b (A+z)) (fun u v => v ≤ elementary b u)) N A y
  | j+3 => fun x y =>
    loops (round (block b) (internal b (j+2))) (block b x) x y

/-- The outermost call at target index i uses elementary counts
and the lower joint estimate at level i-2. At i=3 (the six-counter
base) its local updates are elementary. -/
def top (b i s y : ℕ) : Prop :=
  let N := elementary b s
  let f := if i = 3 then elementary b else block b
  loops (round f (internal b (i-2))) N N y

def InternalBound : Prop :=
  ∀ b, ∃ a t, ∀ j x y, 2 ≤ j → internal b j x y →
    y ≤ (F (j+1))^[a] (max x t)

def TopBound : Prop :=
  ∀ b, ∃ c, ∀ i s y, 3 ≤ i → top b i s y → y ≤ cutoff i c s

end VASS.Budget
