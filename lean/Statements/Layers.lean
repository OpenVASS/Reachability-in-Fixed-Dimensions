import Statements.Actions
import Mathlib.Data.Nat.Pairing

/-! Checkpoints as pairs of forced bridges. A name distinguishes
actions, including at repeated visits to the same control. -/

namespace VASS.Ordinary.Travel

structure Check (d : ℕ) where
  pc : ℕ
  name : ℕ
  amount : Fin d → ℕ
  deriving DecidableEq

variable {d : ℕ}

def Check.bill (c : Check d) : Row d := fun i => c.amount i

namespace Layer

def port (k p : ℕ) := Nat.pair (2*k) p
def middle (k name : ℕ) := Nat.pair (2*k+1) name

def copy (k : ℕ) : Arc d → Arc d := relabel (port k)

def debit (k : ℕ) (c : Check d) : Arc d :=
  ⟨port k c.pc,middle k c.name,-c.bill⟩

def refund (k : ℕ) (c : Check d) : Arc d :=
  ⟨middle k c.name,port (k+1) c.pc,c.bill⟩

def graph (G : List (Arc d)) (m : ℕ) (c : ℕ → Check d) :=
  ((List.range (m+1)).flatMap fun k => G.map (copy k)) ++
    ((List.range m).flatMap fun k => [debit k (c k),refund k (c k)])

def stage (p : ℕ) := (Nat.unpair p).1
def original (p : ℕ) := (Nat.unpair p).2

def tag (a : Arc d) := decide (stage a.dst % 2 = 1)

def Checks : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (m L V l z : ℕ) (c : ℕ → Check d),
    G.length ≤ L → BoundUpdates G V → Native G l z → (∀ k < m, ∀ i, (c k).amount i ≤ V) →
    let P := graph G m c
    P.length ≤ (m+1)*L + m*2 ∧ BoundUpdates P V ∧ Native P l z ∧ Forced P tag ∧
      ∀ g, Generated P g → Generated G g

end Layer
end VASS.Ordinary.Travel
