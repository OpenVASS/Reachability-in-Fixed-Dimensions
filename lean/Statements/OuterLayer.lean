import Statements.MixedEdit
import Statements.MixedGapsAt
import Statements.OuterCost
import Statements.OuterDivided

/-! The last rank above the ordinary subproblem. A prescribed level
and a local graph bound are different reasons for retaining a visit. -/

namespace VASS.Ordinary.Raw.Terminal

namespace Outer

open Linear Linear.Ordered Linear.Grouping Mixed

variable {d : ℕ}

structure Last (d : ℕ) where
  visit : Journey d
  known : Bool

def Last.unknown (z : Last d) : ℕ := if z.known then 0 else 1

def Last.Valid (z : Last d) (r P K : ℕ) :=
  Used z.visit K ∧ cycleRank z.visit.graph = r ∧
  if z.known then Framed z.visit (cycleSpace z.visit.graph) K else LocalBound z.visit P

structure Layer (G : List (Arc d)) (x y : Config d) (r P K n h q : ℕ)
    (t : Tree d (Last d)) : Prop where
  ready : t.ReadyAt Last.visit r K
  valid : ∀ z ∈ t.items, z.Valid r P K
  represents : (t.body Last.visit).Represents G x y
  leaves : (t.body Last.visit).size ≤ n*(2*K+1)
  count : t.items.length ≤ h
  unknown : t.weight Last.unknown ≤ q

end Outer
end VASS.Ordinary.Raw.Terminal
