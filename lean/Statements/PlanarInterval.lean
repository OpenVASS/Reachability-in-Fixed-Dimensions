import Statements.PlanarPiece

/-! Stock selection on an arbitrary interval. The cost in scale
tests and the number of sites have separate multiplicities. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Retain

def Selects {d : ℕ} (G : List (Arc d)) (A : Chunk d) (S : Finset (Fin d))
    (x : Stock d) (a b : ℕ) (m : List (Stock d)) (μ R : ℕ → ℕ) (k n : ℕ) :=
  ∀ p q z, p + Scan.width d (k+z) ≤ q →
    ∃ u v, WindowLeft d p q z u v ∧ Service G A S x a b (μ (R u)) (R v) (n * μ (R u)) m

def PlanarInterval : Prop :=
  ∃ c f g, ∀ {d L r s a b : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (S : Finset (Fin d)) (R : ℕ → ℕ) (x : Stock d) (m : List (Stock d)),
    d ≤ L → G.length ≤ L → BoundUpdates G L → cycleSpace G ≤ H →
    Run G A.start A.word A.finish → (∀ i ∈ A.waiting, A.start.stock i ≤ s) →
    Responsive A.waiting H → 2 ≤ r → rankOn H A.waiting ≤ r+2 →
    rankOn (silentSpace H A.waiting) S ≤ 2 →
    (∃ z ∈ silentSpace H A.waiting, Available S z) →
    b ≤ A.word.length → OfferedList G A a b m →
    x ∈ silentSpace H A.waiting → Ledger.Paid S x m → Monotone R →
    let X := selectionCost c 3 1 L
    let μ := fun v => selectionCost f r 1 (X+s+v)
    Selects G A S x a b m μ R (elementary g L) 1

end VASS.Ordinary.Raw.Terminal.Outer
