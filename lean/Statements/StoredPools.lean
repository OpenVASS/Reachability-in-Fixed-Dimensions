import Statements.RecoverBlocks
import Statements.ProjectedStack

/-! Access to a possibly disconnected inventory in one visited
component. F is stored exactly, W is the entire waiting set. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered

variable {d L V R B A n p q r : ℕ} {G H b w u t : List (Arc d)}
    {W F : Finset (Fin d)} {J : Journey d} {x y z : Config d} {i : Fin d}
    {f : ℕ → ℕ} {v : Stock d} {bs : List (List (Arc d))}

structure StoredVisit (G : List (Arc d)) (F : Finset (Fin d)) (f : ℕ → ℕ)
    (J : Journey d) (L : ℕ) : Prop where
  run : Run J.graph J.start J.word J.finish
  full : J.graph ⊆ J.word
  strong : J.instanceOf.stronglyConnected
  length : J.graph.length ≤ L
  project : ∀ a ∈ J.graph, relabel f a ∈ G
  quiet : ∀ p w, Walk J.graph p w p → Restores F w

def visitCap (d L V : ℕ) := blockSize d L V + L*(2*L+1)

def StoredPools : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (W F : Finset (Fin d)) (f : ℕ → ℕ)
    (J : Journey d) (L V R : ℕ),
    StoredVisit G F f J L → BoundUpdates G V →
    (∀ i ∈ W, (effect J.word i).natAbs ≤ R) →
    let p := f J.start.pc
    let x := marking J.start
    let B := visitCap d L V
    (∀ b, Block J.graph W (blockSize d L V) b → Backed G W F p x B (liftRow (effect b))) ∧
    ∃ v, Committed G W F p x B v ∧
      ∀ i, |(effect J.word i : ℝ) - v i| ≤ (residual d L V R * V : ℕ)

end VASS.Ordinary.Raw.Terminal
