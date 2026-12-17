import Statements.VisitRule

/-! A short expression with one repeated cycle. In the scalar
statement there are no guards. In the rank-one statement the new
word must be a genuine run between the original two configurations. -/

namespace VASS.Ordinary.Raw.Line

variable {d : ℕ}

def shape (G : List (Arc d)) (p q B : ℕ) (u c v : List (Arc d)) :=
  u.length + c.length + v.length ≤ B ∧
    ∃ r, Walk G p u r ∧ Walk G r c r ∧ Walk G r v q

def ScalarWalk : Prop :=
  ∃ b, ∀ {d : ℕ} (G w : List (Arc d)) (p q L : ℕ) (i : Fin d),
    G.length ≤ L → BoundUpdates G L → Walk G p w q →
    ∃ u c v n, shape G p q (elementary b L) u c v ∧
      effect (u ++ copies c n ++ v) i = effect w i

def SinglePower : Prop :=
  ∃ b, ∀ {d : ℕ} (J : Journey d) (L : ℕ),
    d ≤ L → J.graph.length ≤ L → BoundUpdates J.graph L →
    J.instanceOf.stronglyConnected → Run J.graph J.start J.word J.finish → J.graph ⊆ J.word →
    cycleRank J.graph ≤ 1 →
    ∃ u c v n, shape J.graph J.start.pc J.finish.pc (elementary b L) u c v ∧
      Run J.graph J.start (u ++ copies c n ++ v) J.finish

end VASS.Ordinary.Raw.Line
