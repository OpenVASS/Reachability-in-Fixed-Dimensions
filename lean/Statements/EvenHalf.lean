import Statements.Search

/-!
The even-dimensional upper bound of §4 of
"Half the dimension for every even number of counters".
Both allowances are uniform in the physical dimension. The
search evaluates its cutoff and is correct on negative as
well as positive instances.
-/

namespace VASS.Ordinary

def EvenHalf : Prop := EvenBound ∧ SearchBound evenCase floorIndex

end VASS.Ordinary
