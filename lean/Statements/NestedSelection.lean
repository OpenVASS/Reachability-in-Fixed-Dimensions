import Statements.NestedWindows
import Statements.DeferredVisits
import Statements.RankThreeFloor

/-! Interpret the payment for a list of visits by a request on
each later scale. In a word of stock rank at most three, the
outer count depends only on the fixed alphabet. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy

namespace Alphabet

variable {d : ℕ}

def CoveredMoves (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d)) (x : Stock d)
    (a b n : ℕ) (m : List (Stock d)) (M h : ℕ) :=
  ∀ i j, i ≤ a → b ≤ j+1 → i ≤ j → Service G A T x i j M h (n*M) m

def Later (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d)) (f r : ℕ)
    (x : Stock d) (a b n M h : ℕ) (m : List (Stock d)) :=
  NestedWindows d f r (n*M) M h (CoveredMoves G A T x a b n m)

/-- A quiet payment on the next scale is sufficient for an entire
word. The initial stock and every movement belong to the silent space. -/
def NestedSelection : Prop :=
  ∃ c f g, ∀ {d P L s r n : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (T : Finset (Fin d)) (x : Stock d) (m : List (Stock d)) (R : ℕ → ℕ) (p q z : ℕ),
    d ≤ n → P ≤ n → d ≤ L → P ≤ L → G.length ≤ L → BoundUpdates G P →
    (∀ J, Slot G J → J.graph.length ≤ P) → cycleSpace G ≤ H → SmallSpace H L →
    Run G A.start A.word A.finish → (∀ i ∈ A.waiting, A.start.stock i ≤ s) →
    Responsive A.waiting H → 3 ≤ r → rankOn H A.waiting ≤ r+1 →
    rankOn (silentSpace H A.waiting) T ≤ 3 →
    (∃ z ∈ silentSpace H A.waiting, Available T z) →
    OfferedList G A 0 A.word.length m → x ∈ silentSpace H A.waiting →
    Ledger.Paid T x m → Monotone R → p + Scan.width d (elementary g n+1+z) ≤ q →
    ∃ u v, WindowLeft d p q z u v ∧
      let M := selectionCost c r 1 (L+s+R u)
      NestedWindows d f (r-1) (M*M) M (R v)
        (fun N h => Service G A T x 0 A.word.length N h N m)

end Alphabet
end VASS.Ordinary.Raw.Terminal.Outer
