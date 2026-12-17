import Statements.Reward

/-! Short representatives and the obstruction when the two
useful cycles belong to distinct zero-cost components. -/

namespace VASS.Ordinary.Raw.Reward

def JoinedPair : Prop :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (L : ℕ) (i k : Fin d) (σ : ℤ)
    (p q : ℕ) (u v : List (Arc d)), G.length ≤ L → BoundUpdates G L →
    σ.natAbs = 1 → Pair G i k σ u v → Walk G p u p → Walk G q v q →
    SameComponent G p q → ∃ w, Loop G i k σ p w ∧ w.length ≤ elementary c L

def ShortLoop : Prop :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (L : ℕ) (i k : Fin d) (σ : ℤ),
    G.length ≤ L → BoundUpdates G L → σ.natAbs = 1 → Repeatable G i k σ →
    ∃ p w, Loop G i k σ p w ∧ w.length ≤ elementary c L

def SeparatedPair (G : List (Arc d)) (i k : Fin d) (σ : ℤ) :=
  ∃ p q u v, Pair G i k σ u v ∧ Walk G p u p ∧ Walk G q v q ∧ ¬SameComponent G p q

def LoopAlternative : Prop :=
  ∃ c, ∀ {d : ℕ} (J : Journey d) (p : Price d) (i k : Fin d) (σ : ℤ) (L F : ℕ),
    J.graph.length ≤ L → BoundUpdates J.graph L →
    Run J.graph J.start J.word J.finish → p.Proper J.graph →
    σ.natAbs = 1 → gain k σ J.word = (distance J : ℤ) → elementary c L ≤ F →
    0 < p.total J.start J.finish → F*p.total J.start J.finish ≤ distance J →
    F*(effect J.word i).natAbs < distance J →
    let H := unpaid p J.graph
    (∃ q w, Loop H i k σ q w ∧ w.length ≤ elementary c L) ∨
      (¬Repeatable H i k σ ∧ SeparatedPair H i k σ)

end VASS.Ordinary.Raw.Reward
