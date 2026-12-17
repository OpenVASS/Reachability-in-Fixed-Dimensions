import Statements.LocalPrivate

/-! Exact storage can be repeated before choosing sites. The second
test uses only rows that are still active on the kernel of the first
store. The product controls retain both endpoint markings. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W F J D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}

/-- A graph map with identity physical updates and zero displacement
on every stored coordinate around every return. -/
structure ExactMap (G K : List (Arc d)) (f : ℕ → ℕ) (D : Finset (Fin d)) : Prop where
  edge : ∀ a ∈ K, relabel f a ∈ G
  restore : ∀ p w, Walk K p w p → Restores D w

/-- Both endpoints and the projected word belong to the given run. -/
structure ExactRun (G K : List (Arc d)) (f : ℕ → ℕ) (D : Finset (Fin d))
    (x y : Config d) (w : List (Arc d)) (x' y' : Config d) (u : List (Arc d)) : Prop
    extends ExactMap G K f D where
  walk : Run K x' u y'
  first : f x'.pc = x.pc
  last : f y'.pc = y.pc
  initial : x'.stock = x.stock
  final : y'.stock = y.stock
  word : u.map (relabel f) = w

/-- Only coordinates independent of the first store are tested. -/
def RaisedOnKernel (G : List (Arc d)) (H : Space d) (D : Finset (Fin d))
    (A : Chunk d) (B n : ℕ) :=
  ∀ i ∈ A.waiting, (∃ v ∈ silentSpace H D, v i ≠ 0) →
    Raised G A.waiting A.start.pc (marking A.start) B (A.word.take n) i

/-- The failed prefix is supplied by its original private offers.
No visit count for the second product appears in the cost. -/
def KernelSelection : Prop :=
  ∃ c, ∀ {d : ℕ} (G K : List (Arc d)) (f : ℕ → ℕ) (H : Space d)
    (D : Finset (Fin d)) (A : Chunk d) (L s B r n : ℕ),
    d ≤ L → K.length ≤ L → BoundUpdates K L → cycleSpace G ≤ H → ExactMap G K f D →
    Run K A.start A.word A.finish → (∀ i ∈ A.waiting, A.start.stock i ≤ s) →
    D ⊆ A.waiting → 2 ≤ r → rankOn H A.waiting ≤ r + rankOn H D + 1 →
    n ≤ A.word.length → ¬RaisedOnKernel K H D A B n →
    let M := selectionCost c r (d+1) (L+s+B)
    ∀ a b T, a ≤ b → b ≤ n → ∀ m, OfferedList K A a b m →
      ∃ t, AtPeaks K A M T a b t ∧ t.length ≤ M ∧ Coarsens m (t.map Site.move)

end VASS.Ordinary.Raw.Terminal
