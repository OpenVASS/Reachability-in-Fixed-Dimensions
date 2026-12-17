import Statements.Hierarchy
import Statements.VASS

/-!
A concrete, restricted format for many-one reductions. Programs are a way
to *print* a finite list of ordinary signed unit edges. Acceptance is
defined on the resulting graph, independently of any program semantics.
-/

namespace VASS

inductive Program (ι : Type)
  | empty
  | skip
  | act (op : UnitOp ι)
  | seq (p q : Program ι)
  | alt (p q : Program ι)
  | star (p : Program ι)

namespace Program

variable {ι : Type}

def copies (p : Program ι) : ℕ → Program ι
  | 0 => skip
  | n+1 => seq p (copies p n)

def down (p : ℕ → Program ι) : ℕ → Program ι
  | 0 => skip
  | n+1 => seq (p n) (down p n)

def rename (f : State → State) (G : Graph ι) : Graph ι :=
  G.map fun e => ⟨f e.src, e.op, f e.dst⟩

/-- A control change through a fresh intermediate state. -/
def link (i : ι) (n : ℕ) (u v : State) : Graph ι :=
  [⟨u, .inc i, .wire n⟩, ⟨.wire n, .dec i, v⟩]

open State in
def graph (i : ι) : Program ι → Graph ι
  | empty => []
  | skip => link i 0 entry exit
  | act a => [⟨entry, a, exit⟩]
  | seq p q =>
    rename left (p.graph i) ++ rename right (q.graph i) ++
    link i 0 entry (left entry) ++ link i 1 (left exit) (right entry) ++
    link i 2 (right exit) exit
  | alt p q =>
    rename left (p.graph i) ++ rename right (q.graph i) ++
    link i 0 entry (left entry) ++ link i 1 (left exit) exit ++
    link i 2 entry (right entry) ++ link i 3 (right exit) exit
  | star p =>
    rename left (p.graph i) ++ link i 0 entry (right entry) ++
    link i 1 (right entry) exit ++ link i 2 (right entry) (left entry) ++
    link i 3 (left exit) (right entry)

end Program

/-- The arithmetic available to a printer. Exponentiation and the other
operations have fixed nesting depth in a derivation. -/
inductive Arithmetic {X : Type} (V : (X → ℕ) → Prop) : (X → ℕ) → Prop
  | var {f} (h : V f) : Arithmetic V f
  | const (a : ℕ) : Arithmetic V (fun _ => a)
  | add {f g} : Arithmetic V f → Arithmetic V g → Arithmetic V (fun x => f x + g x)
  | sub {f g} : Arithmetic V f → Arithmetic V g → Arithmetic V (fun x => f x - g x)
  | mul {f g} : Arithmetic V f → Arithmetic V g → Arithmetic V (fun x => f x * g x)
  | pow {f g} : Arithmetic V f → Arithmetic V g → Arithmetic V (fun x => f x ^ g x)

/-- A bounded concatenation introduces one index. There is no feedback
from an earlier iteration to the bound or to the next body. -/
def withIndex {X : Type} (V : (X → ℕ) → Prop) (g : X × ℕ → ℕ) : Prop :=
  g = Prod.snd ∨ ∃ f, V f ∧ g = f ∘ Prod.fst

inductive Printable {ι : Type} :
    {X : Type} → ((X → ℕ) → Prop) → (X → Program ι) → Prop
  | const {X : Type} {V : (X → ℕ) → Prop} (p) : Printable V (fun _ => p)
  | seq {X : Type} {V : (X → ℕ) → Prop} {p q : X → Program ι} :
      Printable V p → Printable V q → Printable V (fun x => .seq (p x) (q x))
  | alt {X : Type} {V : (X → ℕ) → Prop} {p q : X → Program ι} :
      Printable V p → Printable V q → Printable V (fun x => .alt (p x) (q x))
  | star {X : Type} {V : (X → ℕ) → Prop} {p : X → Program ι} :
      Printable V p → Printable V (fun x => .star (p x))
  | copies {X : Type} {V : (X → ℕ) → Prop} {p : X → Program ι} {n} :
      Printable V p → Arithmetic V n → Printable V (fun x => (p x).copies (n x))
  | down {X : Type} {V : (X → ℕ) → Prop} {p : X × ℕ → Program ι} {n} :
      Printable (withIndex V) p → Arithmetic V n →
      Printable V (fun x => Program.down (fun j => p (x,j)) (n x))

def inputs (k : ℕ) (f : Word → ℕ) : Prop :=
  f = encode ∨ f = List.length ∨ ∃ c, f = fun w => pad k c w.length

/-- A reduction printed by an elementary expression with fixed predecessor
padding. Both the writing of the program and the expansion to edges are
uniform. Each subprogram occurs once per call in the graph definition. -/
def Reduces (k d : ℕ) (L : Word → Prop) : Prop :=
  ∃ (i : Fin d) (p : Word → Program (Fin d)), Printable (inputs k) p ∧
    ∀ w, L w ↔ ReachesZero ((p w).graph i)

def Hard (k d : ℕ) : Prop := ∀ L, InClass k L → Reduces k d L

end VASS
