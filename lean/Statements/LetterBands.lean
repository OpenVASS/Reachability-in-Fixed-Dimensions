import Statements.LetterCut
import Statements.VisitSlices

/-! Cut a visit at its actual positions into portions with small
travel and isolated changes. One division works for every projection.
The later choice of projection need not be fixed throughout a visit. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d P K E a b : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R D : Finset (Fin d)} {i : Fin d} {x y z : Stock d}
    {p q r t u v w : List (Stock d)} {I : Letter d P} {C : Visit d P} {B : ℝ}

open Outer

variable {n F j : ℕ} {U : ℝ}


def Reduced (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d))
    (C : Visit d P) (x : Stock d) (U : ℝ) :=
  ∃ q, OfferedList G A C.first C.last q ∧ Budget C.letter C.moves q ∧
    Ledger.Paid T x q ∧ (∀ i ∈ T, C.moves.sum i - q.sum i ≤ 0) ∧
    16 * travel Finset.univ q ≤ U

def Alternatives (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d))
    (C : Visit d P) (x : Stock d) (K E : ℕ) (B : ℝ) :=
  ∀ R ⊆ T, Ledger.Floor R x C.moves B ∨
    ((∀ u, u <+: C.moves → mass R (x+u.sum) ≤ 2*B) ∧
      (NoGain C.letter T R → Reduced G A T C x (K * ((1+2*(E:ℝ)*d)*(2*B)))))

inductive LetterBands (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d))
    (I : Letter d P) (K E : ℕ) (B : ℝ) :
    ℕ → ℕ → Stock d → List (Stock d) → ℕ → Prop
  | nil {a b x} : a ≤ b → LetterBands G A T I K E B a b x [] 0
  | cons {a j b x p q n} : p ≠ [] → (Visit.mk a j I p).Valid G A →
      PoolAt G A (Visit.mk a j I p) → Ledger.Paid T x p →
      (p.length = 1 ∨
        (travel T p ≤ B ∧ Alternatives G A T (Visit.mk a j I p) x K E B)) →
      LetterBands G A T I K E B j b (x+p.sum) q n →
      LetterBands G A T I K E B a b x (p++q) (n+1)

def DivideLetter : Prop :=
  ∃ c, ∀ {d P K F : ℕ} (G : List (Arc d)) (A : Chunk d)
    (T : Finset (Fin d)) (C : Visit d P) (x : Stock d) (B : ℝ),
    let E := elementary c (d+1+columnBound d P)
    C.Valid G A → PoolAt G A C → PhysicalRetention G A P T K →
    Ledger.Paid T x C.moves → 0 ≤ B → travel T C.moves ≤ F*B →
    ∃ n ≤ 2*F+1, LetterBands G A T C.letter K E B C.first C.last x C.moves n

end VASS.Ordinary.Raw.Terminal.Retain
