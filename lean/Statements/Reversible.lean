import Statements.Literal
import Statements.Mixed

/-! The price-free case of the ordinary scheduling lemma. The
hypothesis is on the cone of cycle effects. The graph need not
contain reverse edges. -/

namespace VASS.Ordinary.Raw

variable {d : ℕ}

def NoPrice (G : List (Arc d)) :=
  ∀ f, CycleNonnegative G f → ∀ c, SimpleCycle G c → cost f c = 0

def ShallowAt (J : Journey d) (B : ℕ) :=
  ∃ i, (∃ c, SimpleCycle J.graph c ∧ effect c i ≠ 0) ∧
    Limited J.graph J.start J.word i B

def PriceFreeRule : Prop :=
  ∃ c, ∀ {d : ℕ} (J : Journey d) (L : ℕ),
    d ≤ L → J.graph.length ≤ L → BoundUpdates J.graph L →
    J.instanceOf.stronglyConnected → Run J.graph J.start J.word J.finish →
    Paid J → NoPrice J.graph →
    let B := elementary c L
    (∃ P : Sheet d, P.Plain J B) ∨ ShallowAt J B

open Chain

/-- A visit with floors paid on the silent coordinates. The word
may omit any set of edges of the ambient component. -/
structure Served (L : ℕ) (J : Journey d) : Prop where
  length : J.graph.length ≤ L
  updates : BoundUpdates J.graph L
  strong : J.instanceOf.stronglyConnected
  run : Run J.graph J.start J.word J.finish
  paid : Paid J

def UnpricedThree : Prop :=
  ∃ c, ∀ {d : ℕ} (J : Journey d) (L : ℕ),
    0 < L → d ≤ L → Served L J → cycleRank J.graph ≤ 3 →
    NoPrice J.graph → HasPorts J (elementary c L)

/-- The outstanding local rank-three case may assume every active
coordinate peaks and all proper prices are expensive, up to any
prescribed uniform elementary cutoff. -/
def Residual (J : Journey d) (T : ℕ) :=
  (∃ p : Price d, p.Proper J.graph) ∧ ¬ ShallowAt J T ∧
    ∀ p : Price d, p.Proper J.graph → T < p.total J.start J.finish

def ResidualTest (t : ℕ) :=
  ∃ c, ∀ {d : ℕ} (J : Journey d) (L : ℕ),
    0 < L → d ≤ L → Ready L (.visit J) → cycleRank J.graph = 3 →
    Residual J (elementary t L) → HasPorts J (elementary c L)

def ResidualImplication : Prop :=
  ∀ t, ResidualTest t ↔ GapPorts 3

end VASS.Ordinary.Raw
