import Statements.Line
import Statements.Descent

/-! Elementary descriptions for ordinary visits, with no requests on
the size of the new counts or ports. An elementary base at rank one
removes a level from the general rank bound. -/

namespace VASS.Ordinary

namespace Raw

variable {d : ℕ}

structure Sheet.Plain (P : Sheet d) (J : Journey d) (B : ℕ) : Prop where
  size : P.Size B
  holds : ∃ n, P.Equations J.start.stock J.finish.stock n
  restore : ∀ x y n N, 0 < N → P.Equations x y n → (∀ i, n i ≤ N) →
    Connects J x y (B*N)

def PlainBase (r : ℕ) :=
  ∃ c, ∀ {d : ℕ} (J : Journey d) (L : ℕ),
    d ≤ L → Chain.Ready L (.visit J) → cycleRank J.graph ≤ r →
    ∃ P, Sheet.Plain P J (elementary c L)

end Raw

def baseIndex (k r : ℕ) := (r-k)+2

def BaseRankWitness (k : ℕ) :=
  ∃ c, ∀ {d : ℕ} (A : Instance d) (r : ℕ), ComponentCap A.graph r → Reachable A →
    Short A (cutoff (baseIndex k r) c A.size)

def BaseRankSearch (k : ℕ) :=
  ∃ c b, ∀ {d : ℕ} (A : Instance d) (r : ℕ), r ≤ d → ComponentCap A.graph r →
    let z := A.decideWith (baseIndex k r) c
    (z.yes = true ↔ Reachable A) ∧ z.work ≤ cutoff (baseIndex k r) b A.size

def BaseWitness (k : ℕ) := WitnessBound general (baseIndex k)
def BaseSearch (k : ℕ) := SearchBound general (baseIndex k)

end VASS.Ordinary
