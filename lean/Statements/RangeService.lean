import Statements.StockService
import Statements.SupplyStock

/-! A fixed-height selection problem for proper subsets of a test set.
Only movements from the original list occur in a requested piece. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Retain

variable {d P a b c i j k h B K L N n M : ℕ} {G : List (Arc d)} {C : Chunk d}
  {H : Space d} {D E : Visit d P} {cs ds es : List (Visit d P)}
  {m u v : List (Stock d)} {T W : Finset (Fin d)} {x y : Stock d} {α β : ℝ}

def SmallerPieces (G : List (Arc d)) (C : Chunk d) (T : Finset (Fin d))
    (a b M h k : ℕ) (m : List (Stock d)) :=
  ∀ i j R y u, a ≤ i → i ≤ j → j < b → R ⊂ T → u ≠ [] → u ⊆ m →
    OfferedList G C i j u → Ledger.FreeOrder (T \ R) y u → Ledger.Paid R y u →
    Service G C R y i j M h k u

end VASS.Ordinary.Raw.Terminal.Outer
