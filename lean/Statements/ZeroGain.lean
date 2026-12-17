import Statements.Native
import Statements.Gains

/-! TQ Appendix A.3. Separate the effects of all closed control
walks restoring the chosen coordinates, based anywhere in one SCC.
There is no bound on the lengths of the walks in the price test. -/

namespace VASS.Ordinary.Travel

variable {d : ℕ}

def priceSize (d L V : ℕ) := Linear.minorSize d (blockSize d L V * V)

structure Stops (G : List (Arc d)) (p : ℕ) (C U : Finset (Fin d)) (f : Fin d → ℕ)
    (M : ℕ) : Prop where
  active : ∃ i, 0 < f i
  supported : ∀ i ∉ U, f i = 0
  bounded : Linear.Bounded M f
  price : ∀ q w, SameComponent G p q → Walk G q w q → Restores C w →
    0 ≤ cost (signed true f) w

def ZeroAlternative : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (p L V : ℕ) (C U : Finset (Fin d)),
    G.length ≤ L → BoundUpdates G V →
    (∃ cs, Supply G p C U cs) ∨ ∃ f, Stops G p C U f (priceSize d L V)

end VASS.Ordinary.Travel
