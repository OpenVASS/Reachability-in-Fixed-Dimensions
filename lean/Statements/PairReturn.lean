import Statements.RetainStock
import Statements.PaidVisits
import Statements.VisitSlices
import Statements.OuterLetters
import Statements.PlanarTests

/-! The residual at a later pool can be negative on the retained tests.
Only its positive part on an omitted test can cause an intervening deficit.
The bounds below concern the old movements. They do not require a choice
of a replacement or of peak positions. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer

variable {d P K L a b i j h M N n : ℕ} {G : List (Arc d)} {A : Chunk d} {C : Visit d P}
  {H : Space d} {I : Letter d P} {D R : Finset (Fin d)} {x y c : Stock d}
  {m p q u v r s t : List (Stock d)} {α β δ ε : ℝ}
  {cs ds us vs : List (Visit d P)} {Ω : Finset (Letter d P)}

def InsideAllowance (I : Letter d P) (D R : Finset (Fin d))
    (p : List (Stock d)) (c : Stock d) :=
  ∀ v, I.admits v → (∃ u, Preserves p (u++[v])) →
    (∀ i ∈ R, v i ≤ 0) → ∀ i ∈ D \ R, v i ≤ c i

def PairStep (H : Space d) (D : Finset (Fin d)) (I : Letter d P)
    (L : ℕ) (R : Finset (Fin d)) (x : Stock d) (p : List (Stock d)) (c : Stock d) :=
  rankOn H R ≤ 1 ∨
  (∃ T ⊆ R, T.card = 2 ∧ (T = R ∨ x ∈ H) ∧ Sufficient H T R ∧
    mass T (x+p.sum) ≤ L * mass T x ∧ InsideAllowance I D R p c)

/-- The number of pieces and the coordinatewise total of the allowances. -/
inductive PairPieces (H : Space d) (D : Finset (Fin d)) (I : Letter d P) (L : ℕ) :
    Stock d → List (Stock d) → ℕ → Stock d → Prop
  | nil (x) : PairPieces H D I L x [] 0 0
  | cons {x p q R n c b} :
      R ⊆ D → FreeOrder (D \ R) x p → (∀ i ∈ D, 0 ≤ c i) →
      PairStep H D I L R x p c → PairPieces H D I L (x+p.sum) q n b →
      PairPieces H D I L x (p++q) (n+1) (c+b)

/-- Consecutive visits may retain different coordinates, even on adjacent
pieces of a single visit. One suffix pays all accumulated residuals. -/
inductive PairWord (H : Space d) (D : Finset (Fin d)) (L N : ℕ) :
    Stock d → List (Visit d P) → Stock d → Prop
  | nil (x) : PairWord H D L N x [] 0
  | cons {x C n c cs b} :
      n ≤ N → PairPieces H D C.letter L x C.moves n c →
      PairWord H D L N (x+C.moves.sum) cs b → PairWord H D L N x (C::cs) (c+b)

def pairCost (d K L : ℕ) := (4*(K*L*K)+1)*(4*d+2)

end VASS.Ordinary.Raw.Terminal.Redemption
