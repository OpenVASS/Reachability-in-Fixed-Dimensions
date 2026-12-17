import Statements.VisitWord

/-! The usual right endpoint of a visit may move to an interior cut when an
interval is shortened. A letter valid at every such cut survives this operation. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping

variable {d P a b c i j k T L : ℕ} {G u v w : List (Arc d)} {C : Chunk d}
  {J : Journey d} {x y : Config d} {D E : Visit d P} {cs ds es : List (Visit d P)}
  {m : List (Stock d)} {W : Finset (Fin d)}

def PoolAt (G : List (Arc d)) (C : Chunk d) (D : Visit d P) :=
  ∀ k, D.first ≤ k → k ≤ D.last → ∀ T, AllRaised G C T k →
    ∀ z, D.letter.admits z → PermitsMove G C (P + visitCap d P P) T k z

def PoolsAt (G : List (Arc d)) (C : Chunk d) (cs : List (Visit d P)) :=
  ∀ D ∈ cs, PoolAt G C D

def PooledWord : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (C : Chunk d) (P : ℕ),
    Run G C.start C.word C.finish → BoundUpdates G P →
    (∀ J, Slot G J → J.graph.length ≤ P) →
    ∀ m, OfferedList G C 0 C.word.length m →
    ∃ cs : List (Visit d P), Visits G C 0 (C.word.length+1) cs ∧
      cs.length ≤ G.length+1 ∧ cs.flatMap Visit.moves = m ∧ PoolsAt G C cs

end VASS.Ordinary.Raw.Terminal.Outer
