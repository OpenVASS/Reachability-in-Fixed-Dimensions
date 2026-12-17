import Statements.StockService
import Statements.RetainStock

/-! Paid selection on a word of visits. Tests are counted separately
from the number of selected sites. Intervals of visits are half-open. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy

namespace Alphabet

/-- Flexibility at both boundaries accounts for empty subwords. -/
def Cover {d L : ℕ} (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d)) (x : Stock d)
    (a b M h : ℕ) (cs : List (Visit d L)) :=
  ∀ i j, i ≤ a → b ≤ j+1 → i ≤ j →
    Service G A T x i j M h (cs.length*M) (moves cs)

/-- At most k units in the exponent of the common scale interval.
The estimate may be used on any subinterval. -/
def Ask {d L : ℕ} (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d)) (x : Stock d)
    (a b : ℕ) (cs : List (Visit d L)) (μ R : ℕ → ℕ) (p q k : ℕ) :=
  ∀ i j z, p ≤ i → j ≤ q → i + Scan.width d (k+z) ≤ j →
    ∃ u v, WindowLeft d i j z u v ∧ Cover G A T x a b (μ (R u)) (R v) cs

/-- A complete suffix can be reserved if its first visit passes the test.
The prefix is then replaced using the local retention hypothesis. -/
def ReservedPrefix : Prop :=
  ∀ {d L : ℕ} (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d))
    (x : Stock d) (μ R : ℕ → ℕ) (K a b p q k : ℕ)
    (Ω : Finset (Letter d L)) (us : List (Visit d L)) (C : Visit d L) (vs : List (Visit d L)),
    1 ≤ K → Retention G A L T K → VisitTest G A L μ → Monotone R →
    Visits G A a b (us++C::vs) → Uses Visit.letter Ω (us++C::vs) →
    Full Visit.letter Ω (C::vs) → Paid T x (moves (us++C::vs)) →
    AllRaised G A (R q) C.last →
    (∀ a' ds, Visits G A a a' ds → Uses Visit.letter Ω ds →
      ds.length = us.length → Regular T K x ds → Paid T x (moves ds) →
      Ask G A T x a a' ds μ R p q k) →
    Ask G A T x a b (us++C::vs) μ R p q k

end Alphabet
end VASS.Ordinary.Raw.Terminal.Outer
