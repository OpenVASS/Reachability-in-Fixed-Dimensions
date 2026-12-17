import Statements.SelectionStore
import Statements.ProjectedPart

/-! Selection at projected rank r, or at rank r+1 if there is
room for the linear cost in the dimension and edge count.
The access bound is independent of the old ceiling U. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d A B L M V N n m a b c p q r k X Y s h U E : ℕ} {G w u v t : List (Arc d)}
    {W J S : Finset (Fin d)} {x : Row d} {H : Space d} {C : Chunk d}

def selectionCost (c r k x : ℕ) := (F r)^[c*k] (x+c)

def SelectionPart : Prop :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (A : Chunk d) (L s h U r k : ℕ),
    d ≤ L → G.length ≤ L → BoundUpdates G L → A.Good G s h U → 2 ≤ r → 1 ≤ k →
    (rankOn (cycleSpace G) A.waiting ≤ r ∨
      (rankOn (cycleSpace G) A.waiting ≤ r+1 ∧ G.length+d+1 ≤ k)) →
    ∃ t, Selected G Finset.univ A (selectionCost c r k (L+s))
      (selectionCost c r k (L+s+U)) t

end VASS.Ordinary.Raw.Terminal
