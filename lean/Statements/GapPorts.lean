import Statements.Ports
import Statements.Base

/-! Variable-port alternatives for ending rank descent at k. Each
visit can forbid finitely many scale values, with no bound on those
values. A single gap avoids them simultaneously. The size allowance
is polynomial in B with degree depending on local graph data. -/

namespace VASS.Ordinary.Raw.Chain

open Linear

variable {d : ℕ}

def Avoids (g : Finset ℕ) (B R : ℕ) := ∀ n ∈ g, n ≤ B ∨ R ≤ n

def portLimit (R : ℕ) := 2^(R+R/2)

structure Model.Ports (A : Model d) (J : Journey d) (P R N : ℕ) : Prop where
  cols : Fintype.card A.X ≤ 5*P
  rows : Fintype.card A.R + d ≤ 5*P
  coeff : Fits (2^P) A.row
  rhs : SmallReadings (2^(R+P)) A.row A.old
  start : A.input A.old = J.start.stock
  finish : A.output A.old = J.finish.stock
  restore : ∀ v, A.Same v → Bounded (portLimit R) v →
    Connects J (A.input v) (A.output v) N

/-- Local alternatives with uniform elementary graph factors. The
bound on actual traversal length is required for new ports only. -/
def GapPorts (k : ℕ) :=
  ∃ c, ∀ {d : ℕ} (J : Journey d) (L : ℕ),
    0 < L → d ≤ L → Ready L (.visit J) → cycleRank J.graph ≤ k →
    let D := elementary c L
    ∃ g : Finset ℕ, g.card ≤ D ∧ ∀ B R, 2 ≤ B → D ≤ B → B^D ≤ R →
      Avoids g B R → ∃ A : Model d, A.Ports J (B^D) R (elementary c R)

def GapImplication : Prop :=
  ∀ k, GapPorts k → BaseRankWitness k ∧ BaseRankSearch k ∧ BaseWitness k ∧ BaseSearch k

end VASS.Ordinary.Raw.Chain
