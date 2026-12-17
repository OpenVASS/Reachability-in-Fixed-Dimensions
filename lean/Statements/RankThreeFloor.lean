import Statements.PlanarInterval
import Statements.RankEases

/-! Bounded travel relative to a uniform floor on three independent
stock directions. The number of tests is allowed to depend on the
entry price, while the cost of each change stays at index r. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Retain Redemption Linear.Ledger

def RankThreeFloor : Prop :=
  ∀ e, ∃ c f, ∀ {d L r s a b : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (S : Finset (Fin d)) (R : ℕ → ℕ) (x : Stock d) (m : List (Stock d)) (α : ℝ),
    d ≤ L → G.length ≤ L → BoundUpdates G L → cycleSpace G ≤ H → SmallSpace H L →
    Run G A.start A.word A.finish → (∀ i ∈ A.waiting, A.start.stock i ≤ s) →
    Responsive A.waiting H → 2 ≤ r → rankOn H A.waiting ≤ r+2 →
    rankOn (silentSpace H A.waiting) S ≤ 3 →
    (∃ z ∈ silentSpace H A.waiting, Available S z) →
    b ≤ A.word.length → OfferedList G A a b m →
    x ∈ silentSpace H A.waiting → Ledger.Paid S x m →
    0 ≤ α → Ledger.Floor S x m α → travel S m ≤ (selectionCost e 3 1 L : ℝ)*α →
    Monotone R →
    let X := selectionCost c 3 1 L
    let μ := fun v => selectionCost f r 1 (X+s+v)
    Selects G A S x a b m μ R X 1

end VASS.Ordinary.Raw.Terminal.Outer
