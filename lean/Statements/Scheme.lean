import Statements.Base

/-! Linear path schemes on physical VASS. The exponents witnessing
the old traversal are unrestricted. The fixed data count all words
once, including the period, and one unit per factor. -/

namespace VASS.Ordinary.Raw

variable {d : ℕ}

inductive Scheme (G : List (Arc d)) : Config d → Config d → ℕ → Prop
  | power {x y u c v b n} : Line.shape G x.pc y.pc b u c v →
      Run G x (u ++ copies c n ++ v) y → Scheme G x y (b+1)
  | join {x y z m n} : Scheme G x y m → Scheme G y z n → Scheme G x z (m+n)

def Flat (G : List (Arc d)) (x y : Config d) (B : ℕ) :=
  ∃ m, m ≤ B ∧ Scheme G x y m

/-- Here only the dimension, graph length and update magnitudes
enter L. The port markings are arbitrary, as are control numbers. -/
def SchemeBase (k : ℕ) :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (x y : Config d) (w : List (Arc d)) (L : ℕ),
    d ≤ L → G.length ≤ L → BoundUpdates G L → cycleRank G ≤ k →
    Run G x w y → Flat G x y (elementary c L)

def SchemeImplication : Prop :=
  ∀ k, SchemeBase k → BaseRankWitness k ∧ BaseRankSearch k ∧ BaseWitness k ∧ BaseSearch k

end VASS.Ordinary.Raw
