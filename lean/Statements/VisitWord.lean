import Statements.VisitCones

/-! Labelling the cuts of a comparison by the component visits.
Every visit has two inclusive endpoints. Even an empty walk has a cut.
The interval for a list of visits is half-open. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {J : Journey d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}
variable {n j : ℕ} {m₀ m₁ m₂ m₃ : List (Stock d)} {α₀ v₀ v₁ : Stock d}


def AllRaised (G : List (Arc d)) (A : Chunk d) (T k : ℕ) :=
  ∀ i ∈ A.waiting, Raised G A.waiting A.start.pc (marking A.start) T (A.word.take k) i

structure Visit (d L : ℕ) where
  first : ℕ
  last : ℕ
  letter : Letter d L
  moves : List (Stock d)

structure Visit.Valid (C : Visit d L) (G : List (Arc d)) (A : Chunk d) : Prop where
  order : C.first ≤ C.last
  end_le : C.last ≤ A.word.length
  source : OfferedList G A C.first C.last C.moves
  include_moves : ∀ k, C.first ≤ k → k ≤ C.last →
    ∀ v, OfferedAt G A k v → C.letter.admits v
  pool : ∀ T, AllRaised G A T C.last → ∀ v, C.letter.admits v →
    PermitsMove G A (L + visitCap d L L) T C.last v

inductive Visits (G : List (Arc d)) (A : Chunk d) :
    ℕ → ℕ → List (Visit d L) → Prop
  | nil (a) : Visits G A a a []
  | cons {C : Visit d L} {b cs} : C.Valid G A → Visits G A (C.last+1) b cs →
      Visits G A C.first b (C::cs)

def VisitWord : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (A : Chunk d) (L : ℕ),
    Run G A.start A.word A.finish → BoundUpdates G L →
    (∀ J, Slot G J → J.graph.length ≤ L) →
    ∀ m, OfferedList G A 0 A.word.length m →
    ∃ cs : List (Visit d L), Visits G A 0 (A.word.length+1) cs ∧
      cs.length ≤ G.length+1 ∧ cs.flatMap Visit.moves = m

def VisitPools : Prop :=
  ∀ {d L : ℕ} (G : List (Arc d)) (A : Chunk d) (T b : ℕ)
    (C : Visit d L) (cs : List (Visit d L)),
    Visits G A C.first b (C::cs) → AllRaised G A T C.last →
    ∀ m, List.Forall₂ (fun D v => D.letter.admits v) (C::cs) m →
    ∃ t, AtPeaks G A (L + visitCap d L L) T C.first (b-1) t ∧ t.map Site.move = m

end VASS.Ordinary.Raw.Terminal
