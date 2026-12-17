import Statements.Annihilator
import Statements.GroupProduct

/-! Integer control potentials from an actual traversal. The graph
may contain an entire route of strongly connected components and
bridges. Every edge occurs in the designated word. -/

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Journey

variable {d l r p q L M E : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {H : Space d} {J : Finset (Fin d)} {A : Spine d l r} {c : ℕ → Row d}


structure Offsets (G : List (Arc d)) (x : Config d) (c : ℕ → Row d) (L : ℕ) : Prop where
  zero : c x.pc = 0
  norm : Fits L c
  edges : ∀ e ∈ G, Transmit (cycleSpace G) (liftRow (c e.src)) (liftRow (c e.dst)) e.change
  floor : ∀ J, Supported J (cycleSpace G) → Spine.Floor J c x.pc x.stock

def ControlOffsets : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (x y : Config d) (w : List (Arc d)) (M : ℕ),
    Run G x w y → G ⊆ w → BoundUpdates G M →
    let L := G.length*M
    ∃ c, Offsets G x c L ∧
      (∀ {l r : ℕ} (A : Spine d l r), cycleSpace G ≤ A.space → A.Potential G c) ∧
      ∀ H E, cycleSpace G ≤ H → Level H E x.stock →
        ∃ r, Levels G H r (E+L) ∧ liftMark x.stock - r x.pc ∈ H ∧
          ∀ u z, Run G x u z → liftMark z.stock - r z.pc ∈ H

end VASS.Ordinary.Raw.Terminal
