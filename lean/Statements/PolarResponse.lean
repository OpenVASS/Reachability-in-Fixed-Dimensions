import Statements.PhysicalRetention
import Statements.PlanarAsk
import Statements.InactiveRows

/-! The second test on a planar fragment, HD §3. An exact store may
have many controls, even on one original visit. Price private returns
on the original graph. Count tests using the component alphabet of the
product and charge the product size only in the local site estimate. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Retain

/-- The stored comparison can end before the original one. Each cut
preserves the cone of private returns in both directions. -/
structure OfferStore {d : ℕ} (G : List (Arc d)) (A : Chunk d)
    (K : List (Arc d)) (C : Chunk d) : Prop where
  offers : ∀ k ≤ C.word.length, ∀ z, OfferedAt G A k z ↔ OfferedAt K C k z
  lift : ∀ a b M h t, b ≤ C.word.length → AtPeaks K C M h a b t →
    ∃ u, AtPeaks G A M h a b u ∧ u.map Site.move = t.map Site.move

def ReusePrices : Prop :=
  ∃ c, 1 ≤ c ∧ ∀ {d P L : ℕ} (G K : List (Arc d)) (A C : Chunk d),
    d ≤ L → P ≤ L → G.length ≤ L → BoundUpdates G L → OfferStore G A K C →
    ∀ D, PhysicalRetention K C P D (selectionCost c 3 1 L)

/-- The price at index three is taken before seeing the store size.
The index r of the local update may be two. -/
def PolarResponse : Prop :=
  ∃ c f g, ∀ {d P L r s : ℕ} (G K : List (Arc d)) (A C : Chunk d) (H : Space d)
    (S : Finset (Fin d)) (R : ℕ → ℕ) (p q z : ℕ),
    d ≤ L → P ≤ L → G.length ≤ L → BoundUpdates G L → OfferStore G A K C →
    Run K C.start C.word C.finish → (∀ i ∈ C.waiting, C.start.stock i ≤ s) →
    BoundUpdates K P → (∀ J, Slot K J → J.graph.length ≤ P) →
    cycleSpace K ≤ H → Responsive C.waiting H → 2 ≤ r → rankOn H C.waiting ≤ r+1 →
    rankOn (silentSpace H C.waiting) S ≤ 2 →
    (∃ z ∈ silentSpace H C.waiting, Available S z) →
    Monotone R → p + Scan.width d (elementary g L + 1 + z) ≤ q →
    ∀ a b x m, b ≤ C.word.length → OfferedList G A a b m →
      x ∈ silentSpace H C.waiting → Ledger.Paid S x m →
      ∃ u v, WindowLeft d p q z u v ∧
        let X := selectionCost c 3 1 L
        let M := selectionCost f r 1 (X+K.length+s+R u)
        Service G A S x a b M (R v) M m

end VASS.Ordinary.Raw.Terminal.Outer
