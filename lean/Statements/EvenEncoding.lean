import Statements.Ordinary
import Statements.Hierarchy

/-!
The binary reachability language for ordinary VASS.
Counts are unary. A magnitude consists of its little-endian
digits, each preceded by one, followed by zero. A signed
field starts with its sign bit. A negative zero is never
encoded. The order of the edges is part of the encoding.
-/

namespace VASS.Ordinary.EvenMachine

def count (n : ℕ) : Word := List.replicate n true ++ [false]

def digits : Word → Word
  | [] => [false]
  | b :: w => true :: b :: digits w

def magnitude (n : ℕ) : Word := digits n.bits

def signed (z : ℤ) : Word :=
  match z with
  | .ofNat n => false :: magnitude n
  | .negSucc n => true :: magnitude (n+1)

def vector {α : Type} (write : α → Word) : (d : ℕ) → (Fin d → α) → Word
  | 0, _ => []
  | d+1, f => write (f 0) ++ vector write d (Fin.tail f)

variable {d : ℕ}

def configuration (x : Config d) : Word :=
  magnitude x.pc ++ vector magnitude d x.stock

def edge (a : Arc d) : Word :=
  magnitude a.src ++ magnitude a.dst ++ vector signed d a.change

def sequence {α : Type} (write : α → Word) : List α → Word
  | [] => []
  | x :: xs => write x ++ sequence write xs

def pack (A : Instance d) : Word :=
  count d ++ count A.graph.length ++ configuration A.source ++ configuration A.target ++
    sequence edge A.graph

def valid (d : ℕ) (w : Word) : Prop := ∃ A : Instance d, pack A = w

def language (d : ℕ) (w : Word) : Prop :=
  ∃ A : Instance d, pack A = w ∧ Reachable A

def CodeProperties : Prop :=
  (∀ d (A : Instance d), A.size ≤ (pack A).length ∧ (pack A).length ≤ 2*(A.size+1)) ∧
  (∀ d e (A : Instance d) (B : Instance e), pack A = pack B → d = e) ∧
  (∀ d (A : Instance d), language d (pack A) ↔ Reachable A)

end VASS.Ordinary.EvenMachine
