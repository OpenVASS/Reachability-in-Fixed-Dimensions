import Statements.DeferredVisits

/-! The earlier-visit reduction can use a restricted set of permitted
movements and a further test budget within each quiet interval. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Retain

def GuardedVisits : Prop :=
  ∃ c, ∀ {d L : ℕ} (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d))
    (V : SelectionRule G A T) (I : Entrances G A L) (n K e : ℕ) (μ R : ℕ → ℕ) (p q : ℕ),
    SelectionTest V I μ → Monotone R → 1 ≤ K → Retention G A L T K →
    (∀ a b x (cs : List (Visit d L)), Visits G A a b cs → cs.length ≤ n →
      I.allows x → Ledger.Paid T x (moves cs) → Quiet T n K (ratio c d L n K) x cs →
      V.Accepts cs → Query V x a b cs μ R p q e) →
    ∀ a b x (cs : List (Visit d L)), Visits G A a b cs → cs.length ≤ n →
      I.allows x → Ledger.Paid T x (moves cs) → V.Accepts cs →
      ∀ i j z, p ≤ i → j ≤ q →
        i + Scan.width d (testCost d e (Fintype.card (Letter d L))+z) ≤ j →
        ∃ u v, WindowLeft d i j z u v ∧
          V.answer x a b cs.length (μ (R u)) (R v) (moves cs)

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
