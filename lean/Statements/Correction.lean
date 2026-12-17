import Statements.Farkas
import Statements.Bounded

/-!
An inventory for a prescribed direction, or a weak price separating
that direction from the cycle cone. The sign of a price coefficient
is unrestricted. A signed price controls a linear reading only.
-/

namespace VASS.Ordinary

variable {d : ℕ}

def Realizes (G : List (Arc d)) (b : Row d) (cs : List (List (Arc d))) (t : ℕ) :=
  0 < t ∧ (∀ c ∈ cs, SimpleCycle G c) ∧ ∀ i, effect cs.flatten i = t * b i

def Separating (G : List (Arc d)) (b f : Row d) :=
  pairing f b < 0 ∧ CycleNonnegative G f

def CorrectionAlternative : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (b : Row d),
    (∃ cs t, Realizes G b cs t) ↔ ¬ ∃ f, Separating G b f

def CorrectionBound : Prop :=
  ∃ c, ∀ {d : ℕ} (A : Instance d) (B : ℕ) (b : Row d),
    (∀ i, (b i).natAbs ≤ B) →
    let N := elementary c (A.size+B)
    (∃ cs t, Realizes A.graph b cs t ∧ cs.flatten.length ≤ N ∧ t ≤ N) ∨
    (∃ f, Separating A.graph b f ∧ ∀ i, (f i).natAbs ≤ N)

/-- A single nonzero signed row vanishes on every closed control walk
of the whole graph. -/
def Hyperplane (G : List (Arc d)) :=
  ∃ f : Row d, (∃ i, f i ≠ 0) ∧ ∀ p w, Walk G p w p → cost f w = 0

def Priced (G : List (Arc d)) :=
  ∃ f : Row d, (∃ i, f i ≠ 0) ∧ CycleNonnegative G f

def PriceReduction : Prop :=
  ∃ c, ∀ {d : ℕ} (A : Instance d), Priced A.graph →
    ∃ H : Instance d, Hyperplane H.graph ∧ H.size ≤ elementary c A.size ∧
      (Reachable H ↔ Reachable A) ∧ ∀ n, Short H n ↔ Short A n

def oddHyperplane (d : ℕ) (A : Instance d) :=
  7 ≤ d ∧ d % 2 = 1 ∧ Hyperplane A.graph

def oddPrice (d : ℕ) (A : Instance d) :=
  7 ≤ d ∧ d % 2 = 1 ∧ Priced A.graph

def HyperplaneBound := WitnessBound oddHyperplane floorIndex

end VASS.Ordinary
