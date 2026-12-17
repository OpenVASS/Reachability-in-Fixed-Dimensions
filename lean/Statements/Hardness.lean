import Statements.Tape
import Statements.Serialization

/-!
Standard numerical reduction interface. A binary instance code can be
computed with arithmetic, bounded sums and the predecessor function.
A separate time bound includes the fully expanded calls to that function.
The encoding contains only ordinary edges.
-/

namespace VASS

namespace Numerical

def sum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sum f n + f n

/-- Cost of expanding a hierarchy call by its defining loops.
Each loop also pays for its index, input and output in unary. -/
def expansion : ℕ → ℕ → ℕ
  | 0, x => x+2
  | k+1, x =>
    let y := fun i => (F k)^[i] x
    (x+2)*(F (k+1) x + 2) + sum (fun i => expansion k (y i)) (x+1)

inductive Op
  | add | sub | mul | pow

def Op.apply : Op → ℕ → ℕ → ℕ
  | .add => Nat.add
  | .sub => Nat.sub
  | .mul => Nat.mul
  | .pow => Nat.pow

def index {X : Type} (V : (X → ℕ) → Prop) (g : X × ℕ → ℕ) : Prop :=
  g = Prod.snd ∨ ∃ f, V f ∧ g = f ∘ Prod.fst

/-- Straight-line arithmetic and bounded sums, with no bound depending
on the running sum. The two outputs are the value and work. A polynomial
charge for each arithmetic operation allows elementary unary algorithms. -/
inductive Eval (k : ℕ) :
    {X : Type} → ((X → ℕ) → Prop) → (X → ℕ) → (X → ℕ) → Prop
  | var {X : Type} {V : (X → ℕ) → Prop} {f} (h : V f) :
      Eval k V f (fun x => f x + 1)
  | const {X : Type} {V : (X → ℕ) → Prop} (n) :
      Eval k V (fun _ => n) (fun _ => n+1)
  | op {X : Type} {V : (X → ℕ) → Prop} (o : Op) {f g a b} :
      Eval k V f a → Eval k V g b →
      Eval k V (fun x => o.apply (f x) (g x))
        (fun x => a x + b x + (f x + g x + o.apply (f x) (g x) + 2)^4)
  | pred {X : Type} {V : (X → ℕ) → Prop} {f a} :
      Eval k V f a → Eval k V (fun x => F (k-1) (f x))
        (fun x => a x + expansion (k-1) (f x))
  | total {X : Type} {V : (X → ℕ) → Prop} {n a : X → ℕ} {f b : X × ℕ → ℕ} :
      Eval k V n a → Eval k (index V) f b →
      Eval k V (fun x => sum (fun j => f (x,j)) (n x))
        (fun x => a x + sum (fun j => b (x,j)) (n x) +
          (n x+1)*(n x + sum (fun j => f (x,j)) (n x) + 2)^2)

end Numerical

def PredecessorTime (k : ℕ) (f : Word → ℕ) : Prop :=
  ∃ (work : Word → ℕ) (c : ℕ),
    Numerical.Eval k (fun g => g = encode ∨ g = List.length) f work ∧
    ∀ w, work w + f w ≤ pad k c w.length

def TapeHard (k d : ℕ) : Prop :=
  ∀ L, TapeTime k L → ∃ G : Word → Graph (Fin d),
    PredecessorTime k (fun w => serialize (G w)) ∧ ∀ w, L w ↔ ReachesZero (G w)

def TapeLowerBound : Prop := ∀ d : ℕ, 6 ≤ d → TapeHard (d/2) d

end VASS
