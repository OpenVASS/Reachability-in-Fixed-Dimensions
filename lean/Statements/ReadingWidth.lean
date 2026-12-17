import Statements.ReducedHigher

/-! Readings are compared only at repeated visits to a single old
control. At a control admitting cancellation, equality of residues
modulo B+1 determines the stored coordinates unless a wide pair
occurs. This permits arbitrarily high absolute readings. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Chunk d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {β : Stock d}
variable {b a g z M T N : ℕ}

variable {I D : Finset (Fin d)} {f : ℕ → ℕ}
variable {i : Fin d} {ξ η : Stocking d} {u v : List (Arc d)} {a' : Arc d}

def Seen (G : List (Arc d)) (A : Chunk d) (p : ℕ) (ξ : Stocking d) :=
  ∃ u v, A.word = u ++ v ∧ Run G A.start u ⟨p,ξ⟩

def CancelsAt (A : Chunk d) (p : ℕ) :=
  ∃ u v, Walk A.word p u p ∧ Walk A.word p v p ∧
    Restores A.after (u++v) ∧ ¬Restores A.after u

def WidePair (A : Chunk d) (B : ℕ) :=
  ∃ p, CancelsAt A p ∧ ∃ i ∈ A.after, ∃ ξ η, Seen A.word A p ξ ∧
    Seen A.word A p η ∧ ξ i + B < η i

def RigidStore (K : List (Arc d)) (f : ℕ → ℕ) (D : Finset (Fin d)) :=
  ∀ p q w, Walk K p w q → f p = f q → Restores D w → p = q

def readingBound (d P B : ℕ) := P * (B+1)^d * (B+1)^d

def ReadingAlphabet : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (A : Chunk d) (L P s h U : ℕ),
    G.length ≤ L → Alphabet G P → A.Good G s h U →
    ∃ K f C, K.length ≤ storedSize d L s ∧ BoundUpdates K P ∧
      StoredChunk G K f A.after A C ∧ C.Good K s h U ∧
      ∀ B, ¬WidePair A B → Alphabet K (readingBound d P (min s B))

end VASS.Ordinary.Raw.Terminal.Outer
