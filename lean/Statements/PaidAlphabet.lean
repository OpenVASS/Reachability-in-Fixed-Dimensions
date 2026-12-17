import Statements.PaidVisits
import Statements.SupplyStock

/-! Induction on the visit alphabet with stock tests.
Only the constants in the scale count depend on the alphabet.
The number of sites has a separate bound per visit. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy

namespace Alphabet

def fragmentCost (k t : ℕ) := (t+1)*k+t
def blockCost (d k e : ℕ) := fragmentCost k d + e + 2
def testBase (d e : ℕ) := (2*d+2)*(d+e+4)
def testCost (d e s : ℕ) := testBase d e ^ (s+1)

/-- A constraint on the entrance that survives every complete visit.
For example the stock may lie in a fixed movement space. -/
structure Entrances {d : ℕ} (G : List (Arc d)) (A : Chunk d) (L : ℕ) where
  allows : Stock d → Prop
  step : ∀ x, allows x → ∀ C : Visit d L, C.Valid G A → allows (x+C.moves.sum)

/-- The remaining obligation on a whole word that admits omission
of one test on each piece. Only the number e of scale tests is charged
here. The number of pieces B may depend on the current graph. -/
def OnEasy {d : ℕ} (G : List (Arc d)) (A : Chunk d) (L : ℕ) (T : Finset (Fin d))
    (I : Entrances G A L) (B n : ℕ) (μ R : ℕ → ℕ) (p q e : ℕ) :=
  ∀ (a b : ℕ) (x : Stock d) (cs : List (Visit d L)),
    Visits G A a b cs → cs.length ≤ n → I.allows x → Ledger.Paid T x (moves cs) →
    Easy T B x cs → Ask G A T x a b cs μ R p q e

def OnLetters {d L : ℕ} (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d))
    (I : Entrances G A L) (n : ℕ) (μ R : ℕ → ℕ) (p q k : ℕ) (Ω : Finset (Letter d L)) :=
  ∀ (a b : ℕ) (x : Stock d) (cs : List (Visit d L)),
    Visits G A a b cs → cs.length ≤ n → I.allows x → Ledger.Paid T x (moves cs) →
    Uses Visit.letter Ω cs → Ask G A T x a b cs μ R p q k

def PaidAlphabet : Prop :=
  ∃ c, ∀ {d L : ℕ} (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d))
    (I : Entrances G A L) (K n e : ℕ) (μ R : ℕ → ℕ) (p q : ℕ),
    1 ≤ K → T.Nonempty → Retention G A L T K → VisitTest G A L μ → Monotone R →
    let B := pieces d n K (ratio c d L n K)
    OnEasy G A L T I B n μ R p q e →
    ∀ Ω : Finset (Letter d L), OnLetters G A T I n μ R p q (testCost d e Ω.card) Ω

end Alphabet
end VASS.Ordinary.Raw.Terminal.Outer
