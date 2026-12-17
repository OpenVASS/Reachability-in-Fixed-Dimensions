import Statements.PoolExchange

/-! TM §2, after the ordinary separation of the tested totals.
Split off the generators that spend anything on a small outside
row. The residual left for the pool lies on the outside face. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

def FaceResidual : Prop :=
  ∃ e, ∀ {d P B a b n : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (J : Letter d B) (R S : Finset (Fin d)) (cs : List (Visit d P))
    (m p : List (Stock d)) (α : ℝ),
    cycleSpace G ≤ H → Visits G A a b cs → Subcones J cs → cs.length ≤ n →
    Assigned Visit.letter Letter.generates cs p →
    (∀ v ∈ p, ∀ i ∈ S, v i = 0) → (∀ i ∈ R, p.sum i = 0) →
    Budget J m p → 0 ≤ α →
    let E := elementary e (d+n+P+B)
    ∃ q t, Assigned Visit.letter Letter.generates cs q ∧
      Assigned Visit.letter Letter.generates cs t ∧ Preserves p (q++t) ∧
      (∀ v ∈ q++t, ∀ i ∈ S, v i = 0) ∧
      (∀ i ∈ R, q.sum i = 0) ∧ (∀ i ∈ R, t.sum i = 0) ∧
      travel Finset.univ q ≤ E*α ∧
      Face (silentSpace H A.waiting) (fees J) (allowance m) α (allowance t)

end VASS.Ordinary.Raw.Terminal.Redemption
