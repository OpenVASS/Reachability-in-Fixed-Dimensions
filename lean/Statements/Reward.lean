import Statements.Opposite

/-! Zero-cost rewards in the gain direction, with a separate
orientation so the gain coordinate need not increase in the
original traversal. All walks here are on control graphs. -/

namespace VASS.Ordinary.Raw.Reward

variable {d : ℕ}

def gain (k : Fin d) (σ : ℤ) (w : List (Arc d)) := σ * effect w k

def Loop (G : List (Arc d)) (i k : Fin d) (σ : ℤ) (p : ℕ) (w : List (Arc d)) :=
  Walk G p w p ∧ effect w i = 0 ∧ 0 < gain k σ w

def Repeatable (G : List (Arc d)) (i k : Fin d) (σ : ℤ) :=
  ∃ p w, Loop G i k σ p w

def Pair (G : List (Arc d)) (i k : Fin d) (σ : ℤ) (u v : List (Arc d)) :=
  SimpleCycle G u ∧ SimpleCycle G v ∧ 0 < effect u i ∧ effect v i < 0 ∧
    0 < effect u i * gain k σ v - effect v i * gain k σ u

def Slope (G : List (Arc d)) (i k : Fin d) (σ : ℤ) (L : ℕ) :=
  ∃ a b : ℤ, 0 < b ∧ a.natAbs ≤ L ∧ b.natAbs ≤ L ∧
    ∀ w, SimpleCycle G w → b * gain k σ w ≤ a * effect w i

def Alternatives : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (L : ℕ) (i k : Fin d) (σ : ℤ),
    G.length ≤ L → BoundUpdates G L → σ.natAbs = 1 →
    (∃ c, SimpleCycle G c ∧ effect c i = 0 ∧ 0 < gain k σ c) ∨
    (∃ u v, Pair G i k σ u v) ∨ Slope G i k σ (L*L+1)

def unpaid (p : Price d) (G : List (Arc d)) := G.filter fun e => p.fee e == 0

def ForcedReward : Prop :=
  ∃ c, ∀ {d : ℕ} (J : Journey d) (p : Price d) (i k : Fin d) (σ : ℤ) (L F : ℕ),
    J.graph.length ≤ L → BoundUpdates J.graph L →
    Run J.graph J.start J.word J.finish → p.Proper J.graph →
    σ.natAbs = 1 → gain k σ J.word = (distance J : ℤ) → elementary c L ≤ F →
    0 < p.total J.start J.finish → F*p.total J.start J.finish ≤ distance J →
    F*(effect J.word i).natAbs < distance J →
    (∃ c, SimpleCycle (unpaid p J.graph) c ∧ effect c i = 0 ∧ 0 < gain k σ c) ∨
      (∃ u v, Pair (unpaid p J.graph) i k σ u v)

end VASS.Ordinary.Raw.Reward
