import Statements.Joint

/-! Preparing the actual support of an arbitrary visit and exposing
its component route. The number of leaves counts visits and bridges.
The upper bound on cycle rank survives the split. -/

namespace VASS.Ordinary.Raw.Chain

variable {d : ℕ}

def Ready (L : ℕ) : Chain d → Prop
  | visit J => J.graph.length ≤ L ∧ BoundUpdates J.graph L ∧
      J.instanceOf.stronglyConnected ∧ Run J.graph J.start J.word J.finish ∧ J.graph ⊆ J.word
  | bridge x y => ∀ i, ((y i : ℤ) - x i).natAbs ≤ L
  | join s r => s.last = r.first ∧ Ready L s ∧ Ready L r

noncomputable def above (i : ℕ) : Chain d → ℕ
  | visit J => if i ≤ cycleRank J.graph then 1 else 0
  | bridge .. => 0
  | join s r => above i s + above i r

structure Represents (s : Chain d) (G : List (Arc d)) (x y : Config d) : Prop where
  first : s.first = x.stock
  last : s.last = y.stock
  rank : ∀ i, cycleRank G < i → above i s = 0
  project : ∀ a b k, s.Exec a b k → ∃ u, Run G (Journey.atStock x a) u
    (Journey.atStock y b) ∧ u.length ≤ k

def SplitVisit : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (x y : Config d) (w : List (Arc d)) (L : ℕ),
    Run G x w y → G.length ≤ L → BoundUpdates G L →
    ∃ s, Ready L s ∧ s.Represents G x y ∧ s.size ≤ 2*G.length+1

end VASS.Ordinary.Raw.Chain
