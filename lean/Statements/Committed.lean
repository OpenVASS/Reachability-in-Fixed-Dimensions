import Statements.Playback

/-! A committed pool in a peak part. The planned block restores
all waiting counters W. Access to its copies must be legal and
restoring only on F, the counters without a prior release.
The extra inventory of each trip is bounded uniformly in k. -/

namespace VASS.Ordinary.Travel

open Linear Linear.Ordered

variable {d n p q K E L M B V T N : ℕ} {G w b : List (Arc d)}
  {W F : Finset (Fin d)} {x : Row d} {v : Stock d} {P : Pool d n}

def Backed (G : List (Arc d)) (W F : Finset (Fin d)) (p : ℕ)
    (x : Row d) (L : ℕ) (v : Stock d) :=
  ∃ b, Block G W L b ∧ liftRow (effect b) = v ∧
    ∀ k : ℕ, ∃ w r, Return G F F x p w ∧ w.Perm (copies b k ++ r) ∧ r.length ≤ L

def Committed (G : List (Arc d)) (W F : Finset (Fin d)) (p : ℕ)
    (x : Row d) (L : ℕ) := Conic (Backed G W F p x L)

def CommittedPool : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (W F : Finset (Fin d)) (p : ℕ) (x : Row d)
    (v : Stock d) (L M E : ℕ), BoundUpdates G L → F ⊆ W →
    Committed G W F p x L v →
    let K := multiplier d L L M E
    let U := pieceSize d L L M + returnSize d L L M E
    ∃ n ≤ d, ∃ P : Pool d n, P.Plans v ∧
      P.Valid G F p x (pieceSize d L L M * L) L K U E ∧
      ∀ z, ∃ b, Block G W U b ∧ effect b = P.column z

end VASS.Ordinary.Travel
