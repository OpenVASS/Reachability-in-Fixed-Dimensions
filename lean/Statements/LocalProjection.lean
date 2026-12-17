import Statements.SelectionVisits

/-! Projected height and selection when the residual rank is small in each
component. The components may have different cycle spaces. The rank of the
whole graph can exceed the rank allowed in each component. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

/-- The exact store on F is charged only against its own component's space. -/
def LocalProjection {d : ℕ} (G : List (Arc d)) (W F : Finset (Fin d)) (r : ℕ) :=
  ∀ Z, Slot G Z → rankOn (cycleSpace Z.graph) W ≤ r + rankOn (cycleSpace Z.graph) F

def LocalVisits : Prop :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (W F : Finset (Fin d))
      (x y : Config d) (w : List (Arc d)) (L s B r : ℕ),
    d ≤ L → G.length ≤ L → BoundUpdates G L → F ⊆ W →
    Run G x w y → (∀ i ∈ W, x.stock i ≤ s) → Travel.Below F (marking x) w B →
    2 ≤ r → LocalProjection G W F r →
    WithinCuts G W x.pc y.pc (marking x) w (selectionCost c r (d+1) (L+s+B))

def LocalSelection : Prop :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (A : Chunk d) (L s h U r k : ℕ),
    d ≤ L → G.length ≤ L → BoundUpdates G L → A.Good G s h U → 2 ≤ r → d+1 ≤ k →
    LocalProjection G A.waiting A.after r →
    ∃ t, Selected G Finset.univ A (selectionCost c r k (L+s))
      (selectionCost c r k (L+s+U)) t

end VASS.Ordinary.Raw.Terminal
