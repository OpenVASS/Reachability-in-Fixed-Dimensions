import Statements.FreeSelection
import Statements.OmitTests

/-! A selection for a consecutive list of movements. The end cuts may coincide.
The site count and the local access bound are charged separately. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d L M N h F P B U k a b c i j p q : ℕ} {J T D W : Finset (Fin d)} {H : Space d}
  {G : List (Arc d)} {C : Chunk d} {u v m : List (Stock d)} {x y : Stock d}

def Service (G : List (Arc d)) (C : Chunk d) (T : Finset (Fin d)) (x : Stock d)
    (a b M h N : ℕ) (m : List (Stock d)) :=
  ∃ t, AtPeaks G C M h a b t ∧ t.length ≤ N ∧
    Ledger.Preserves m (t.map Site.move) ∧ Ledger.Paid T x (t.map Site.move)

end VASS.Ordinary.Raw.Terminal.Outer
