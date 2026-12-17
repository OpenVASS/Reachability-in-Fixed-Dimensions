import Mathlib.Data.Nat.Size
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Relation

/-!
Ordinary VASS with binary data. The finite controls are precisely the
controls occurring on an edge or at one of the two designated endpoints.
Updates are vectors of signed integers. A step requires every resulting
counter to be nonnegative. The length of a trace counts edges.
-/

namespace VASS.Ordinary

structure Config (d : ℕ) where
  pc : ℕ
  stock : Fin d → ℕ
  deriving DecidableEq

structure Arc (d : ℕ) where
  src : ℕ
  dst : ℕ
  change : Fin d → ℤ
  deriving DecidableEq

structure Instance (d : ℕ) where
  source : Config d
  target : Config d
  graph : List (Arc d)

variable {d : ℕ}

def Arc.Fires (a : Arc d) (x y : Config d) : Prop :=
  x.pc = a.src ∧ y.pc = a.dst ∧
  ∀ i, (y.stock i : ℤ) = x.stock i + a.change i

inductive Run (G : List (Arc d)) : Config d → List (Arc d) → Config d → Prop
  | nil (x) : Run G x [] x
  | cons {x y z a w} : a ∈ G → Arc.Fires a x y → Run G y w z → Run G x (a::w) z

def Reachable (A : Instance d) : Prop := ∃ w, Run A.graph A.source w A.target

def Short (A : Instance d) (n : ℕ) : Prop :=
  ∃ w, Run A.graph A.source w A.target ∧ w.length ≤ n

def Instance.control (A : Instance d) (p : ℕ) : Prop :=
  p = A.source.pc ∨ p = A.target.pc ∨ ∃ a ∈ A.graph, p = a.src ∨ p = a.dst

def Instance.stronglyConnected (A : Instance d) : Prop :=
  ∀ p q, A.control p → A.control q →
    Relation.ReflTransGen (fun u v => ∃ a ∈ A.graph, u = a.src ∧ v = a.dst) p q

/-- One field per control and per counter, with a delimiter, a sign for
signed fields, and the number of bits in the magnitude. -/
def Config.size (x : Config d) : ℕ :=
  x.pc.size + 1 + ∑ i, ((x.stock i).size + 1)

def Arc.size (a : Arc d) : ℕ :=
  a.src.size + a.dst.size + 2 + ∑ i, ((a.change i).natAbs.size + 2)

/-- Dimension and edge count are included even for edgeless graphs.
A constant factor suffices to encode the delimiters in binary. -/
def Instance.size (A : Instance d) : ℕ :=
  d + A.graph.length + A.source.size + A.target.size + (A.graph.map Arc.size).sum

end VASS.Ordinary
