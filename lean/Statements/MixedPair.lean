import Statements.MixedDescent
import Statements.LastSupply
import Statements.MixedGapsAt

/-! Local progress at the two ranks above an ordinary gap.
The predicate P describes inherited slots that already have their own proposals. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Budget Linear Linear.Ordered Linear.Grouping

noncomputable section

variable {d : ℕ}

def Valid (r b : ℕ) (P : Journey d → Prop) (e : Entry) (X : ℕ) (j : Job d) :=
  match j.tier with
  | .original => (d = r+2 ∧ cycleRank j.visit.graph = d ∧
      Original j.visit e.initial e.test b) ∨ P j.visit
  | .framed => Used j.visit X ∧ cycleSpace j.visit.graph ≤ j.space ∧
      dimension j.space = r+1 ∧ LocalBound j.visit e.cap ∧
      (Chain.Ready e.cap (.visit j.visit) ∨ Framed j.visit j.space X ∧ Positive j.space)
  | .last => Used j.visit X ∧ cycleSpace j.visit.graph ≤ j.space ∧ dimension j.space = r ∧
      Outer.LastData j.visit j.space e.cap X

def Event (r b : ℕ) (P : Journey d → Prop) (e : Entry) (X N : ℕ) (j : Job d) :=
  (j.tier ≠ .original ∧ Low j.visit j.active (j.inlet X) (j.outlet X) N) ∨
  ∃ u : Tree d (Job d), u.ReadyAt Job.visit r N ∧
    (u.body Job.visit).Represents j.visit.graph j.visit.start j.visit.finish ∧
    (u.body Job.visit).size ≤ N ∧ (∀ a ∈ u.items, Valid r b P e N a) ∧
    Pending.children (quota d e.cap) j.tier (u.items.map (Job.pending N))

def TaskStep : Prop :=
  ∃ c, ∀ {d r b X U : ℕ} (P : Journey d → Prop) (j : Job d) (e : Entry),
    d ≤ X → e.Fits X → Valid r b P e X j → j.tier ≠ .original →
    ((j.task e X).Drop U → Event r b P e X (elementary c (X+U)) j) ∧
    ∀ Y Z M E s K, (j.task e X).Full X Y Z U M E → M ≤ s → K ≤ Z →
      Event r b P e X (elementary c (X+U+K+E)) j ∨ Provides j.visit M s K

end
end VASS.Ordinary.Raw.Terminal.Mixed.Pair
