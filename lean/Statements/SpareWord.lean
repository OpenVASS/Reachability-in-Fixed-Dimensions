import Statements.SpareEases
import Statements.RetainStock

/-! A word with a uniform bound for the number of rank drops inside each visit. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Retain Redemption

def SpareWord {d P : ℕ} (S : Space d) (T : Finset (Fin d)) (t B : ℕ)
    (x : Stock d) (cs : List (Visit d P)) :=
  ∀ us V vs, cs = us ++ V::vs →
    ∃ n ≤ B, SpareEases S T t (x+(moves us).sum) V.moves n

end VASS.Ordinary.Raw.Terminal.Outer
