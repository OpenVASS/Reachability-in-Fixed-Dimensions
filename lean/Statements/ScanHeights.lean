import Statements.ScanBatch
import Statements.MixedRoute

/-! The simultaneous heights at the rank-five base. The number of
elementary steps is fixed using only the dimension and the number of
scans. The bound on a single step includes the height needed by the
joint terminal call at the current bottom. -/

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping

/-- X bounds the old small data. The parameters c and z are the costs
of the common call and any additional initial preparation. -/
def ScanHeights : Prop :=
  (∃ b, ∀ d k r, k ≤ r → batchLength d k + 1 ≤ elementary b (d+r)) ∧
  ∀ c z, ∃ a, ∀ {I : Type} [Fintype I] {d : ℕ} (Z : I → ScanTask d) (L X n : ℕ),
    d ≤ L → L ≤ X → batchLength d (Fintype.card I) + 1 ≤ n →
    (∀ i, (Z i).Valid L X) → (∀ i, dimension (Z i).space ≤ 5) →
    let N := (elementary a)^[n] X
    (∃ i, (Z i).Drop N) ∨
      ∃ M, elementary z X ≤ M ∧
        let s := Mixed.size L M
        let K := elementary c s
        M ≤ s ∧ s ≤ K ∧ K ≤ N ∧ ∀ i, (Z i).Full L M K N M N

end VASS.Ordinary.Raw.Terminal
