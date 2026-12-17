import Statements.PhysicalRetention
import Statements.SplitResidual

/-! A letter cannot produce large positive changes on omitted sites
without moving the retained tests unless the letter already admits a
positive change with those tests fixed. Apply this to every suffix to
lower the entrance and the exit by the same amount. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d P K E a b : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R D : Finset (Fin d)} {i : Fin d} {x y z : Stock d}
    {p q r t u v w : List (Stock d)} {I : Letter d P} {C : Visit d P} {B : ℝ}


def NoGain (I : Letter d P) (T R : Finset (Fin d)) :=
  ∀ z, I.admits z → (∀ i ∈ R, z i = 0) → ∀ i ∈ T \ R, z i ≤ 0

def LetterPrice : Prop :=
  ∃ c, ∀ {d P : ℕ} (I : Letter d P) (T R : Finset (Fin d)),
    let E := elementary c (d+1+columnBound d P)
    NoGain I T R → ∀ z, I.admits z → ∀ i ∈ T \ R,
      z i ≤ E * mass R (variation z)

def LetterCut : Prop :=
  ∃ c, ∀ {d P K : ℕ} (G : List (Arc d)) (A : Chunk d)
    (T R : Finset (Fin d)) (C : Visit d P) (x : Stock d) (B : ℝ),
    let E := elementary c (d+1+columnBound d P)
    R ⊆ T → C.Valid G A → PhysicalRetention G A P T K → NoGain C.letter T R →
    Ledger.Paid T x C.moves → (∀ u, u <+: C.moves → mass R (x+u.sum) ≤ B) →
    ∃ q, OfferedList G A C.first C.last q ∧ Budget C.letter C.moves q ∧
      Ledger.Paid T x q ∧ (∀ i ∈ T, C.moves.sum i - q.sum i ≤ 0) ∧
      16 * travel Finset.univ q ≤ K * ((1+2*(E:ℝ)*d)*B)

end VASS.Ordinary.Raw.Terminal.Retain
