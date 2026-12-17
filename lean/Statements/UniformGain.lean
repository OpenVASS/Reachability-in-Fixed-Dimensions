import Statements.Approximate
import Statements.SparseGain

/-! TQ A.2. Uniform gain for returns with arbitrary initial readings
at possibly different roots. Each new return uses an original base
and only arcs from that base's old return. -/

namespace VASS.Ordinary.Travel
open Linear

variable {d : ℕ}

structure Loop (d : ℕ) where
  base : ℕ
  entry : Row d
  word : List (Arc d)
  deriving DecidableEq

def Loop.gain (a : Loop d) : Row d := effect a.word

def Loop.valid (a : Loop d) (G : List (Arc d)) (S C : Finset (Fin d)) :=
  Return G S C a.entry a.base a.word

def Loop.fromOld (a : Loop d) (l : List (Loop d)) :=
  ∃ b ∈ l, a.base = b.base ∧ a.entry = b.entry ∧ a.word ⊆ b.word

def amount (d L V M : ℕ) := gainCount d (pieceSize d L V M * V)

def accuracy (d L V M : ℕ) := amount d L V M * V + 1

def levels (d L V : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 =>
    let M := levels d L V n
    M + cutoff d L V M (accuracy d L V M) + 1

def localSize (d L V M : ℕ) :=
  amount d L V M * (returnSize d L V M (accuracy d L V M) + 1)

def gainSize (d L V : ℕ) :=
  (Finset.range (d*d+1)).sup fun n => localSize d L V (levels d L V n)

def UniformGain : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (S C U : Finset (Fin d)) (L V : ℕ)
    (l : List (Loop d)), G.length ≤ L → BoundUpdates G V → S ⊆ C →
    (∀ a ∈ l, a.valid G S C) → positiveSum Loop.gain U l →
    ∃ u : List (Loop d), (∀ a ∈ u, a.valid G S C ∧ a.fromOld l) ∧
      positiveSum Loop.gain U u ∧ (u.map Loop.word).flatten.length + u.length ≤ gainSize d L V

end VASS.Ordinary.Travel
