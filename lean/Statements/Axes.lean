import Statements.Gains
import Statements.Correction

/-!
Closed walks in a strongly connected graph. Gains concern a selected
set of counters. The stronger axis conclusion requires the absence of
any nonzero weak price, including one of mixed sign.
-/

namespace VASS.Ordinary

variable {d : ℕ}

def ClosedGain : Prop :=
  ∃ c, ∀ {d : ℕ} (A : Instance d), A.stronglyConnected →
    ∀ p, A.control p → ∀ rev S, (∃ cs, Gaining A.graph rev S cs) →
      ∃ w, Walk A.graph p w p ∧ w.length ≤ elementary c A.size ∧
        ∀ i ∈ S, 0 < oriented rev (effect w i)

/-- A closed walk at the specified control realizes a positive
integral multiple of an arbitrary prescribed direction. -/
def ClosedDirection : Prop :=
  ∃ c, ∀ {d : ℕ} (A : Instance d), A.stronglyConnected → ¬ Priced A.graph →
    ∀ p, A.control p → ∀ (B : ℕ) (b : Row d), (∀ i, (b i).natAbs ≤ B) →
    let L := elementary c (A.size+B)
    ∃ w, ∃ t : ℕ, Walk A.graph p w p ∧ w.length ≤ L ∧ 0 < t ∧ t ≤ L ∧
      ∀ i, effect w i = (t : ℤ)*b i

def Axis (G : List (Arc d)) (p D L : ℕ) :=
  ∀ (i : Fin d) (neg : Bool), ∃ w, Walk G p w p ∧ w.length ≤ L ∧
    ∀ j, effect w j = if j = i then oriented neg D else 0

def CommonModulus : Prop :=
  ∃ c, ∀ {d : ℕ} (A : Instance d), A.stronglyConnected → ¬ Priced A.graph →
    ∀ p, A.control p → ∃ D, 0 < D ∧ D ≤ elementary c A.size ∧
      Axis A.graph p D (elementary c A.size)

end VASS.Ordinary
