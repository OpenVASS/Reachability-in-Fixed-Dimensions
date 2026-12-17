import Statements.PaidAlphabet
import Statements.PlanarTests

/-! A single price for all paid intervals on a planar projection. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Retain

def PlanarAsk : Prop :=
  ∃ c, ∀ {d P n K : ℕ} (G : List (Arc d)) (C : Chunk d) (H : Space d) (S : Finset (Fin d))
    (μ R : ℕ → ℕ) (p q : ℕ),
    cycleSpace G ≤ H → rankOn (silentSpace H C.waiting) S ≤ 2 →
    (∃ z ∈ silentSpace H C.waiting, Available S z) →
    1 ≤ K → (∀ D, D ⊆ S → Retention G C P D K) →
    VisitTest G C P μ → Monotone R →
    (∀ v, G.length ≤ μ v) → (∀ v, BoundUpdates G (μ v)) →
    (∀ v, pieces d n K (ratio c d P n K) * (4*d+2) ≤ μ v) →
    let k := Alphabet.testCost d 0 (Fintype.card (Letter d P))
    ∀ (a b : ℕ) (x : Stock d) (bs : List (Visit d P)),
      Visits G C a b bs → bs.length ≤ n → x ∈ silentSpace H C.waiting →
      Ledger.Paid S x (moves bs) → Alphabet.Ask G C S x a b bs μ R p q k

end VASS.Ordinary.Raw.Terminal.Outer
