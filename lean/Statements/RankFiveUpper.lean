import Statements.Carry
import Statements.Descent
import Statements.Search

/-! An ordinary consequence of the lower call. The cycle spaces
may be different and the ambient width can be greater than five. -/

namespace VASS.Ordinary

def rankFive (d : ℕ) (A : Instance d) := ComponentCap A.graph 5

def RankFiveUpper : Prop :=
  WitnessBound rankFive (fun _ => 3) ∧
    SearchBound rankFive (fun _ => 3)

end VASS.Ordinary
