import Statements.SelectionBands

/-! A simultaneous scan with room for two iterations at the lower
index. The number of steps depends on the size of the family and
the allowance for selection at a single step. -/

namespace VASS.Ordinary.Raw.Terminal

def twoCalls (j x : ℕ) := (F j)^[2] x

def ScanLimit (a j k n X : ℕ) := (F j)^[a*k*n] (X+a)

def ScanResult {I : Type} {d : ℕ} (Z : I → ScanTask d) (j X N : ℕ) :=
  (∃ i, (Z i).Drop N) ∨
    ∃ M, X ≤ M ∧ twoCalls j M ≤ N ∧ ∀ i, (Z i).Full X M (twoCalls j M) N M N

def CarryBands : Prop :=
  ∃ a, ∀ {I : Type} [Fintype I] {d : ℕ} (Z : I → ScanTask d) (X n j k : ℕ),
    d ≤ X → batchLength d (Fintype.card I) + 1 ≤ n → 2 ≤ j → 1 ≤ k →
    (∀ i, (Z i).Valid X X) → (∀ i, (Z i).Suitable j k) →
    ScanResult Z j X (ScanLimit a j k n X)

end VASS.Ordinary.Raw.Terminal
