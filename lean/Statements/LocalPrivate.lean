import Statements.LocalProjection
import Statements.FreeSelection

/-! Projected control of private returns in each component.
A failed test certifies the guard set on an entire prefix. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

/-- The support of a run may omit unvisited components, but it must
retain all possible return walks at every visited position. -/
structure RouteSupport {d : ℕ} (G : List (Arc d)) (p : ℕ) (w K : List (Arc d)) : Prop where
  graph : K ⊆ G
  size : K.length ≤ G.length
  word : w ⊆ K
  loops : ∀ u v i, w = u ++ v → Walk G p u i → ∀ g, Walk G i g i → g ⊆ K

def RouteProjection {d : ℕ} (G : List (Arc d)) (p : ℕ) (w : List (Arc d))
    (W F : Finset (Fin d)) (r : ℕ) :=
  ∃ K, RouteSupport G p w K ∧ LocalProjection K W F r

/-- A failed prefix supplies enough exact coordinates in every component. -/
def LocalFailedSelection : Prop :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (A : Chunk d) (L s B r T n : ℕ),
    d ≤ L → G.length ≤ L → BoundUpdates G L →
    Run G A.start A.word A.finish → (∀ i ∈ A.waiting, A.start.stock i ≤ s) → 2 ≤ r →
    n ≤ A.word.length →
    RouteProjection G A.start.pc (A.word.take n) A.waiting
      (Unraised G A.waiting A.start.pc (marking A.start) B (A.word.take n)) r →
    let M := selectionCost c r (d+1) (L+s+B)
    ∀ a b, a ≤ b → b ≤ n → ∀ m, OfferedList G A a b m →
      ∃ t, AtPeaks G A M T a b t ∧ t.length ≤ M ∧ Coarsens m (t.map Site.move)

/-- Every single waiting coordinate suffices for a failed prefix.
No global bound on the projected rank of the union of components is needed. -/
def LocalVisitTest : Prop :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (A : Chunk d) (L P s r : ℕ),
    d ≤ L → P ≤ L → G.length ≤ L → BoundUpdates G P →
    Run G A.start A.word A.finish → (∀ i ∈ A.waiting, A.start.stock i ≤ s) → 2 ≤ r →
    (∀ i ∈ A.waiting, LocalProjection G A.waiting {i} r) →
    VisitTest G A P (fun B => selectionCost c r (d+1) (L+s+B))

end VASS.Ordinary.Raw.Terminal
