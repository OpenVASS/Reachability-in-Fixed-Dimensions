import Statements.PackVisits

/-! Keep one boundary per tested coordinate and the designated
first visits for the simultaneous exchange and the payment. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer

def PackPeaks : Prop :=
  ∀ {d P a b n : ℕ} (G : List (Arc d)) (A : Chunk d) (cs : List (Visit d P))
    (T : Finset (Fin d)) (f : Fin d → List (Visit d P)),
    Visits G A a b cs → PoolsAt G A cs → LetterBlocks n cs → (∀ i ∈ T, f i <+: cs) →
    ∃ ds, VisitPack G A a b cs ds ∧ ds.length ≤ (T.card+1)*n ∧
      ∀ i ∈ T, ∃ us, us <+: ds ∧ moves us = moves (f i)

def PackSupply : Prop :=
  ∀ {d P a b n k : ℕ} (G : List (Arc d)) (A : Chunk d) (F : Visit d P)
    (us : List (Visit d P)) (Ω : Finset (Letter d P)),
    Visits G A a b (F::us) → PoolsAt G A (F::us) → LetterBlocks n (F::us) →
    Ω.Nonempty → Greedy.Complete Visit.letter Ω (k+1) (F::us) →
    ∃ vs, VisitPack G A a b (F::us) (F::vs) ∧ vs.length ≤ (k+1)*n ∧
      Greedy.Complete Visit.letter Ω (k+1) (F::vs)

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
