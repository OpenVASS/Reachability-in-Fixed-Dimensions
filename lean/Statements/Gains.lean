import Statements.Bounded
import Statements.Gordan

/-!
The cycle gain test of the six-counter argument, on an arbitrary
subset of physical coordinates. A list of cycles is an inventory.
Its flattening is used for effects and need not itself be a walk.
-/

namespace VASS.Ordinary

variable {d : ℕ}

def oriented (rev : Bool) (z : ℤ) : ℤ := if rev then -z else z

def Gaining (G : List (Arc d)) (rev : Bool) (S : Finset (Fin d))
    (cs : List (List (Arc d))) :=
  (∀ c ∈ cs, SimpleCycle G c) ∧ ∀ i ∈ S, 0 < oriented rev (effect cs.flatten i)

def Blocks (G : List (Arc d)) (rev : Bool) (S : Finset (Fin d)) (f : Fin d → ℕ) :=
  (∃ i, 0 < f i) ∧ (∀ i ∉ S, f i = 0) ∧ CycleNonnegative G (signed (!rev) f)

def CycleAlternative : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (rev : Bool) (S : Finset (Fin d)),
    (∃ cs, Gaining G rev S cs) ↔ ¬ ∃ f, Blocks G rev S f

def BoundedAlternative : Prop :=
  ∃ c, ∀ {d : ℕ} (A : Instance d) (rev : Bool) (S : Finset (Fin d)),
    (∃ cs, Gaining A.graph rev S cs ∧ cs.flatten.length ≤ elementary c A.size) ∨
    (∃ f, Blocks A.graph rev S f ∧ Linear.Bounded (elementary c A.size) f)

/-- A one-sided absolute bound using just the fixed coordinates on
the selected side of a run. For rev = true the fixed side is the exit. -/
def OneSided : Prop :=
  ∃ c, ∀ {d : ℕ} (A : Instance d) (rev : Bool) (S : Finset (Fin d)),
    (¬ ∃ cs, Gaining A.graph rev S cs) →
    ∃ f, Blocks A.graph rev S f ∧ Linear.Bounded (elementary c A.size) f ∧
      ∀ (M : ℕ) (x y z : Config d) (u v : List (Arc d)),
        Run A.graph x u y → Run A.graph y v z →
        (∀ i ∈ S, (if rev then z else x).stock i ≤ M) →
        (Linear.read (signed (!rev) f) y.stock).natAbs ≤ (M+1)*elementary c A.size

def oddFailedGain (d : ℕ) (A : Instance d) :=
  7 ≤ d ∧ d % 2 = 1 ∧ ∃ rev S, ¬ ∃ cs, Gaining A.graph rev S cs

end VASS.Ordinary
