import Statements.EvenTables

/-! Represent an arbitrary binary VASS with two numeric
tables. The first row carries the two endpoints. The rest
carry source and destination controls and the positive and
negative parts of each update. -/

namespace VASS.Ordinary.EvenMachine

def row (d b z t : ℕ) : Config d :=
  ⟨table b (d+1) z t 0,fun i => table b (d+1) z t (i.val+1)⟩

def arcAt (d b z y t : ℕ) : Arc d :=
  ⟨table b (d+1) z (t+1) 0,table b (d+1) y (t+1) 0,
    fun i => (table b (d+1) z (t+1) (i.val+1) : ℤ) -
      table b (d+1) y (t+1) (i.val+1)⟩

def candidate (d m b z y : ℕ) : Instance d :=
  ⟨row d b z 0,row d b y 0,List.ofFn (fun i : Fin m => arcAt d b z y i.val)⟩

def tableLimit (d m b : ℕ) := (b^(d+1))^(m+1)

def Candidates : Prop :=
  ∀ d (A : Instance d) (s : ℕ), A.size ≤ s →
    d ≤ s ∧ A.graph.length ≤ s ∧
    ∃ z < tableLimit d A.graph.length (2^s),
    ∃ y < tableLimit d A.graph.length (2^s),
      candidate d A.graph.length (2^s) z y = A

def ValidTest : Prop :=
  ∀ d w, valid d w ↔
    ∃ m < w.length + 1, ∃ z < tableLimit d m (2^w.length), ∃ y < tableLimit d m (2^w.length),
      pack (candidate d m (2^w.length) z y) = w

end VASS.Ordinary.EvenMachine
