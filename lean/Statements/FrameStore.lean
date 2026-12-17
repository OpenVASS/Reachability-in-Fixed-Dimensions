import Statements.FirstPanel

/-! Store one bounded scalar on the full route. Physical updates
are unchanged in order. All new executions project, even if the
stocks at the two outer ports have changed. -/

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping

variable {d l r n b s p q L M E B D X N : ℕ} {G w u v : List (Arc d)}
  {F Z W : Journey d} {f : Row d} {J : Finset (Fin d)} {H : Space d}


/-- The run either visits every edge or has a certified control
potential and nonnegative floors on inactive rows. The second case
allows keeping the component graph of an exact store. -/
structure Used (F : Journey d) (L : ℕ) : Prop where
  length : F.graph.length ≤ L
  updates : BoundUpdates F.graph L
  run : Run F.graph F.start F.word F.finish
  coverage : F.graph ⊆ F.word ∨ ∀ M, BoundUpdates F.graph M →
    ∃ c, Offsets F.graph F.start c (F.graph.length*M)

structure Refines (Z F : Journey d) : Prop where
  first : Z.start.stock = F.start.stock
  last : Z.finish.stock = F.finish.stock
  changes : Travel.changes Z.word = Travel.changes F.word
  project : ∀ x y k, Connects Z x y k → Connects F x y k

structure Framed (F : Journey d) (H : Space d) (L : ℕ) : Prop where
  used : Used F L
  space : cycleSpace F.graph ≤ H
  small : SmallSpace H L
  level : Level H L F.start.stock

def LocalBound (F : Journey d) (L : ℕ) :=
  BoundUpdates F.graph L ∧
    ∀ G, G ⊆ F.graph → ∀ W, Slot G W → W.graph.length ≤ L

structure StoredRoute (Z F : Journey d) (f : Row d) (B L : ℕ) : Prop where
  refines : Refines Z F
  graph : Z.graph ⊆ Store.product F.graph f B
  path : Z.word.map (Store.project B) = F.word
  start : Z.start = Store.liftConfig f B F.start
  finish : Z.finish = Store.liftConfig f B F.finish
  used : Used Z (L*Store.width B)
  updates : BoundUpdates Z.graph L
  space : ∀ H, cycleSpace F.graph ≤ H → cycleSpace Z.graph ≤ wall H f
  localSize : CycleNonnegative F.graph f → LocalBound Z L

def frameSize (d L B : ℕ) :=
  L*Store.width B + generatorSize d L L + representativeSize d L L L B

def FrameStore : Prop :=
  ∀ {d : ℕ} (F : Journey d) (f : Row d) (L B : ℕ),
    Used F L → Store.InBox F.graph f B F.start F.word →
    ∃ Z, StoredRoute Z F f B L ∧
      ∀ H, Framed F H L → Active H f → PriceBound f L →
        Framed Z (wall H f) (frameSize d L B)

end VASS.Ordinary.Raw.Terminal
