import Statements.VisitCredit
import Statements.StockService
import Statements.AdvanceSupport

/-! Each piece draws against a fraction of the same receiving visit.
The bound on the buffer is coordinatewise and only concerns omitted rows. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P a b i j h M N n : ℕ} {G : List (Arc d)} {A : Chunk d} {C : Visit d P}
  {H : Space d} {I : Letter d P} {D R : Finset (Fin d)} {x y c : Stock d}
  {m p q f g u v r s t : List (Stock d)} {α β δ ε : ℝ}

def Takes (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (D : Finset (Fin d)) (C : Visit d P) (M h N : ℕ) (β ε : ℝ)
    (a b : ℕ) (p : List (Stock d)) :=
  ∀ i j R x u, a ≤ i → i ≤ j → j ≤ b → R ⊂ D → u ≠ [] → u ⊆ p →
    OfferedList G A i j u → FreeOrder (D \ R) x u → Ledger.Paid R x u →
    ∃ w f g r s,
      AtPeaks G A M h i j w ∧ w.length ≤ N ∧
      Receipt H D R u (w.map Site.move) f g r s ∧ Ledger.Paid R x (w.map Site.move) ∧
      (∀ l ∈ D, reserveCost D R r s l ≤ ε) ∧
      Budget C.letter (scaled β C.moves) (f++r) ∧ (∀ z ∈ g++s, C.letter.admits z)

def ZeroTakes (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (D : Finset (Fin d)) (M h N a b : ℕ) (p : List (Stock d)) :=
  ∀ i j R x u, a ≤ i → i ≤ j → j ≤ b → R ⊂ D → u ≠ [] → u ⊆ p →
    OfferedList G A i j u → FreeOrder (D \ R) x u → Ledger.Paid R x u →
    ∃ w f g r s,
      AtPeaks G A M h i j w ∧ w.length ≤ N ∧
      Receipt H D R u (w.map Site.move) f g r s ∧ Ledger.Paid R x (w.map Site.move) ∧
      reserveCost D R r s ≤ 0

end VASS.Ordinary.Raw.Terminal.Redemption
