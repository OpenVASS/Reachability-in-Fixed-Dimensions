import Statements.CutOffers

/-! Divide each original visit at a common variation cutoff.
The number of fragments may depend on the cutoff. The number
of consecutive blocks of equal letters still uses only the
original visit count. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer

variable {d P : ℕ}

inductive LetterBlocks : ℕ → List (Visit d P) → Prop
  | nil : LetterBlocks 0 []
  | cons {n} {cs ds : List (Visit d P)} {I : Letter d P} :
      (∀ F ∈ cs, F.letter = I) → LetterBlocks n ds → LetterBlocks (n+1) (cs++ds)

def ShortPiece (T : Finset (Fin d)) (α : ℝ) (p : List (Stock d)) :=
  travel T p ≤ α ∨ ∃ v, p = [v]

def VisitDivision : Prop :=
  ∀ {d P a b L : ℕ} (G : List (Arc d)) (A : Chunk d)
    (T : Finset (Fin d)) (cs : List (Visit d P)) (α : ℝ),
    Visits G A a b cs → PoolsAt G A cs → (∀ F ∈ cs, RegularCuts G A F) →
    0 ≤ α → travel T (moves cs) ≤ (L:ℝ)*α →
    ∃ ds, Visits G A a b ds ∧ PoolsAt G A ds ∧ moves ds = moves cs ∧
      ds.length ≤ cs.length*(2*L+1) ∧ LetterBlocks cs.length ds ∧
      ∀ E ∈ ds, ShortPiece T α E.moves ∧ E.moves ≠ [] ∧
        ∃ F ∈ cs, F.letter = E.letter ∧ Budget F.letter F.moves E.moves

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
