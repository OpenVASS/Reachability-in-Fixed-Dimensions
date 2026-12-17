import Statements.NestedReply
import Statements.LastSupply
import Statements.Search

/-! The residual affine requests of HD §4.2 and the unshifted
ordinary case of OH. All counts here use entering data. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d : ℕ}

inductive AffineSource (G : List (Arc d)) (H : Space d) (C : Chunk d)
    (n L r : ℕ) : Prop where
  | short : 2*r ≤ dimension H → dimension H ≤ 2*r+1 → G.length ≤ n → BoundUpdates G n →
      AffineSource G H C n L r
  | letters (P : ℕ) : dimension H = 2*r → P ≤ n → P ≤ L → Alphabet G P →
      AffineSource G H C n L r
  | few (P : ℕ) : dimension H = 2*r → P ≤ n → FewBridges G C.word P →
      AffineSource G H C n L r

def AffineRequests : Prop :=
  ∃ c g, ∀ {d r : ℕ} (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
      (C : Chunk d) (n L s h U : ℕ),
    4 ≤ r → d ≤ n → d ≤ L → G.length ≤ L → BoundUpdates G L → cycleSpace G ≤ H →
    Supported J H → Responsive J H → AffineSource G H C n L r →
    HardPiece G H J C n L r s h U → NestedReply G J C n L r s h U c g

end VASS.Ordinary.Raw.Terminal.Outer

namespace VASS.Ordinary

def EvenFromAffine : Prop :=
  Raw.Terminal.Outer.AffineRequests → EvenBound ∧ SearchBound evenCase floorIndex

end VASS.Ordinary
