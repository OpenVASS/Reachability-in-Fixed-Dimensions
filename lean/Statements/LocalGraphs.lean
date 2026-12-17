import Statements.StripCells

/-! The weak branch of the exact store in HD §3. Along this
interval the set of offers at each cut can be computed on a
component of size bounded before the storage height was chosen. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping

def CutGraphs {d : ℕ} (G : List (Arc d)) (A : Chunk d) (D a b : ℕ) :=
  ∀ j, a ≤ j → j < b → ∀ x, Run G A.start (A.word.take j) x →
    ∃ Q ⊆ G, Q.length ≤ D ∧
      Offers G A.waiting x.pc (marking x) = Offers Q A.waiting x.pc (marking x)

def LocalCells : Prop :=
  ∃ c, ∀ {d a b T L : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d) (i : Fin d),
    d ≤ L → G.length ≤ L → BoundUpdates G L → cycleSpace G ≤ H → Responsive A.waiting H →
    OnSlot G A a b →
    i ∈ Unraised G A.waiting A.start.pc (marking A.start) T (A.word.take b) →
    ∃ B K C, PrivateStore G A H i b B K C ∧ BoundUpdates K L ∧
      K.length ≤ (T+1)*elementary c L ∧
      ((Pooled K C a b L (K.length+1) ∧ CutGraphs K C L a (b+1)) ∨
        Pooled K C a b (L+K.length) (elementary c L))

end VASS.Ordinary.Raw.Terminal.Outer
