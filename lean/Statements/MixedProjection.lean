import Statements.Mixed
import Statements.ReducedHigher

/-! A mixed-coordinate store retains whole components, with their
original word and both endpoint markings. The component count is
independent of the capacity. A component of maximal projected rank
inherits the floors on all its inactive waiting coordinates. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W F I D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}
variable {i j : Fin d} {A' J Z : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

structure MixedProduct (J Z : Journey d) (W : Finset (Fin d))
    (i : Fin d) (f : ℕ → ℕ) (L B M : ℕ) : Prop where
  path : ExactRun J.graph Z.graph f {i} J.start J.finish J.word Z.start Z.finish Z.word
  reduced : Reduced J Z L ((B+1)*M)
  bounded : Limited Z.graph Z.start Z.word i B
  rank : rankOn (cycleSpace Z.graph) W + 1 ≤ rankOn (cycleSpace J.graph) W
  inactive : InactiveRows Z.graph Z.start
    (W \ working (silentSpace (cycleSpace J.graph) {i}) W)
  route : ∃ js bs, ComponentRoute Z.graph Z.start Z.word Z.finish js bs ∧ js.length ≤ M ∧
    ∀ A ∈ js, rankOn (cycleSpace J.graph) W ≤ rankOn (cycleSpace A.graph) W + 1 →
      (cycleSpace A.graph).map (mask W) =
        (silentSpace (cycleSpace J.graph) {i}).map (mask W) ∧
      working (cycleSpace A.graph) W = working (silentSpace (cycleSpace J.graph) {i}) W ∧
      InactiveRows A.graph A.start (W \ working (cycleSpace A.graph) W) ∧
      ∀ j ∈ W \ working (cycleSpace A.graph) W, Floor (back A.graph) A.finish j

def MixedProjection : Prop :=
  ∃ c, ∀ {d : ℕ} (J : Journey d) (W : Finset (Fin d)) (i : Fin d) (L B : ℕ),
    d ≤ L → J.graph.length ≤ L → BoundUpdates J.graph L →
    J.instanceOf.stronglyConnected → Run J.graph J.start J.word J.finish →
    Paid J → i ∈ W → BothSigns J.graph i → Limited J.graph J.start J.word i B →
    ∃ Z f, MixedProduct J Z W i f L B (elementary c L)

end VASS.Ordinary.Raw.Terminal
