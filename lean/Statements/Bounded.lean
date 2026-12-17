import Statements.Paths
import Statements.Search

/-!
Sufficient hypotheses for elementary reachability. The weight vectors
are quantified here. They need not be included in the input encoding.
Each counter may use a different vector and a different orientation.
-/

namespace VASS.Ordinary

variable {d : ℕ}

/-- The sign of the *price*. The weights before applying it are
always nonnegative. -/
def signed (neg : Bool) (f : Fin d → ℕ) : Row d :=
  fun i => if neg then -(f i : ℤ) else f i

def Controlled (G : List (Arc d)) (i : Fin d) :=
  ∃ (neg : Bool) (f : Fin d → ℕ), 0 < f i ∧ CycleNonnegative G (signed neg f)

def FullyControlled (A : Instance d) := ∀ i, Controlled A.graph i

def CoordinateBound : Prop :=
  ∃ c, ∀ {d : ℕ} (A : Instance d) i, Controlled A.graph i →
    ∀ w, Run A.graph A.source w A.target →
    ∀ u v y, w = u ++ v → Run A.graph A.source u y → y.stock i ≤ elementary c A.size

def ControlledBound : Prop :=
  ∃ c, ∀ {d : ℕ} (A : Instance d), FullyControlled A → Reachable A →
    Short A (elementary c A.size)

/-- A deterministic elementary decision procedure on the indicated class.
Its cutoff depends on the binary input size alone. -/
def ControlledSearch : Prop :=
  ∃ c b, ∀ {d : ℕ} (A : Instance d), FullyControlled A →
    let a := A.search (elementary c A.size) A.source
    (a.yes = true ↔ Reachable A) ∧ a.work + paddingWork c A.size ≤ elementary b A.size

end VASS.Ordinary
