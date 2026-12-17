import Statements.MultiStore
import Statements.WalkPrices
import Statements.Normals

/-! The two reductions outside the selected catalogue groups. -/

namespace VASS.Ordinary.Journey
open Linear Linear.Ordered Linear.Grouping

variable {d : ℕ}

def effects (G : List (Arc d)) :=
  {v : Stock d | ∃ u, SimpleCycle G u ∧ liftRow (effect u) = v}

def OnLevels (W : Journey d) (H : Space d) (E : ℕ) :=
  ∀ u v y, W.word = u ++ v → Run W.graph W.start u y → Level H E y.stock

structure Priced (W : Journey d) (H : Space d) (f : Row d) (E B : ℕ) : Prop where
  run : Run W.graph W.start W.word W.finish
  levels : W.OnLevels H E
  space : effects W.graph ⊆ H
  size : PriceBound f B
  sign : CycleNonnegative W.graph f
  box : Store.InBox W.graph f B W.start W.word

def capacity (d M E B : ℕ) := max B (faceSize d d (minorSize d M) E B)

def Shrunk (W : Journey d) (H : Space d) (M E B : ℕ) :=
  ∃ (fs : List (Row d)) (Q : ℕ) (K : Space d),
    fs.length ≤ d ∧ (∀ f ∈ fs, PriceBound f (B+1)) ∧ Q ≤ capacity d M E B ∧
    K ≤ H ∧ dimension K + 2 ≤ dimension H ∧
    let G' := MultiStore.graph W.graph Q fs
    G'.length ≤ W.graph.length * Store.width (capacity d M E B) ^ d ∧
    (∀ f ∈ fs, Store.InBox W.graph f Q W.start W.word) ∧
    (∃ u, Run G' (MultiStore.lift Q W.start fs) u (MultiStore.lift Q W.finish fs) ∧
      u.map (MultiStore.project Q fs) = W.word) ∧
    ∀ G, G ⊆ G' → ∀ p u, Walk G p u p → liftRow (effect u) ∈ K

def LowerVisit : Prop :=
  ∀ {d : ℕ} (W : Journey d) (H : Space d) (f : Row d) (M E B : ℕ),
    SmallSpace H M → W.Priced H f E B → Lower H (effects W.graph) f → W.Shrunk H M E B

end VASS.Ordinary.Journey
