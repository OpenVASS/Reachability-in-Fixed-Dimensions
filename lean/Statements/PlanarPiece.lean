import Statements.StripCells

/-! HD §3. On a planar stock fragment a failed test can be
followed by tests at the preceding index r. The price at three is
fixed before any heights are supplied. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Retain

/-- A local version of PolarResponse. A letter bound is needed only
for a list of visits covering the selected interval. -/
def PolarIntervals : Prop :=
  ∃ c f g, ∀ {d P L r s : ℕ} (G K : List (Arc d)) (A C : Chunk d) (H : Space d)
    (S : Finset (Fin d)) (R : ℕ → ℕ) (p q z : ℕ),
    d ≤ L → P ≤ L → G.length ≤ L → BoundUpdates G L → OfferStore G A K C →
    Run K C.start C.word C.finish → (∀ i ∈ C.waiting, C.start.stock i ≤ s) →
    BoundUpdates K P →
    cycleSpace K ≤ H → Responsive C.waiting H → 2 ≤ r → rankOn H C.waiting ≤ r+1 →
    rankOn (silentSpace H C.waiting) S ≤ 2 →
    (∃ z ∈ silentSpace H C.waiting, Available S z) →
    Monotone R → p + Scan.width d (elementary g L + 1 + z) ≤ q →
    ∀ a b x m, b ≤ C.word.length → Pooled K C a b P (K.length+1) →
      OfferedList G A a b m →
      x ∈ silentSpace H C.waiting → Ledger.Paid S x m →
      ∃ u v, WindowLeft d p q z u v ∧
        let X := selectionCost c 3 1 L
        let M := selectionCost f r 1 (X+K.length+s+R u)
        Service G A S x a b M (R v) M m

/-- The original projected rank can be r+2. The whole call spends
an elementary number of tests and has local update at index r. -/
def PlanarPiece : Prop :=
  ∃ c f g, ∀ {d L r s a b : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (S : Finset (Fin d)) (R : ℕ → ℕ) (p q z : ℕ) (x : Stock d) (m : List (Stock d)),
    d ≤ L → G.length ≤ L → BoundUpdates G L → cycleSpace G ≤ H →
    (∀ i ∈ A.waiting, A.start.stock i ≤ s) → Responsive A.waiting H →
    2 ≤ r → rankOn H A.waiting ≤ r+2 →
    rankOn (silentSpace H A.waiting) S ≤ 2 →
    (∃ z ∈ silentSpace H A.waiting, Available S z) →
    OnSlot G A a b → OfferedList G A a b m →
    x ∈ silentSpace H A.waiting → Ledger.Paid S x m →
    Monotone R → p + Scan.width d (elementary g L + z) ≤ q →
    ∃ u v, WindowLeft d p q z u v ∧
      let X := selectionCost c 3 1 L
      let M := selectionCost f r 1 (X+s+R u)
      Service G A S x a b M (R v) M m

end VASS.Ordinary.Raw.Terminal.Outer
