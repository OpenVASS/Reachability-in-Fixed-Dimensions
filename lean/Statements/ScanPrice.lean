import Statements.CarryBands

/-! The iteration count is fixed by the entry data n. The argument X
can increase after every replacement. -/

namespace VASS.Ordinary.Raw.Terminal

def scanPrice (a j n X : ℕ) := (F j)^[elementary a n] (n+X)

def PricedBands : Prop :=
  ∃ a, ∀ {I : Type} [Fintype I] {d : ℕ} (Z : I → ScanTask d) (X n j : ℕ),
    d ≤ X → d ≤ n → Fintype.card I ≤ n → 2 ≤ j →
    (∀ i, (Z i).Valid X X) → (∀ i, (Z i).Suitable j (2*n+1)) →
    ScanResult Z j X (scanPrice a j n X)

end VASS.Ordinary.Raw.Terminal
