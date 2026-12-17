import Statements.VisitCones
import Statements.SelectionBands
import Statements.SelectionCrossing
import Statements.MixedOffers

/-! Local data for the only part of a long framed sweep that can still
need a movement choice at projected rank one above the scan index. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d : ℕ}

def Alphabet (G : List (Arc d)) (P : ℕ) :=
  BoundUpdates G P ∧ ∀ K, K ⊆ G → ∀ Z, Slot K Z →
    Z.graph.length ≤ P ∧ ∀ W, ∃ C : Letter d P, C.represents K Z W

def Settled (G : List (Arc d)) (J : Finset (Fin d)) (C : Chunk d)
    (c r k L s h U : ℕ) :=
  let M := selectionCost c r k (L+s)
  let E := selectionCost c r k (L+s+U)
  ∃ t, Licensed G C M h t ∧ t.length ≤ M ∧
    (∀ i ∈ J \ C.waiting, ∀ u v, t = u ++ v →
      -(E : ℝ) ≤ (C.start.stock i : ℝ) + billSum u i) ∧
    ∀ i, |(C.start.stock i : ℝ) + billSum t i - C.finish.stock i| ≤ E

structure Late (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
    (C : Chunk d) (P B r k L s h U : ℕ) : Prop where
  good : C.Good G s h U
  final : C.after = ∅
  waiting : C.waiting ⊆ J
  level : ∀ u v z, C.word = u ++ v → Run G C.start u z → Level H (L+L*L) z.stock
  actual : rankOn (cycleSpace G) C.waiting = r+1
  uncompressed : ¬Compressible (silentSpace H C.waiting) (J \ C.waiting)
  projected : rankOn H C.waiting = r+1
  silent : dimension (silentSpace H C.waiting) = 3
  long : k < G.length+d+1
  support : Supported (J \ C.waiting) (silentSpace H C.waiting)
  signs : ∃ a : Stocking d, Linear.Bounded B a ∧
    liftMark a ∈ silentSpace H C.waiting ∧ Available (J \ C.waiting) (liftMark a)
  letters : Alphabet G P
  noCut : ¬Crosses G H C r (s+L) h

def OpenEnd (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
    (t : List (Chunk d)) (P B c r k L s h U : ℕ) :=
  ∃ C, t.getLast? = some C ∧ Late G H J C P B r k L s h U ∧ ¬Settled G J C c r k L s h U

end VASS.Ordinary.Raw.Terminal.Outer
