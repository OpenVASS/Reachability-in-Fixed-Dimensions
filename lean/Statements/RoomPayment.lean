import Statements.HardPayment
import Statements.StockService

/-! Allow an elementary increase of the error used for the stock tests.
The bound on the accessible sites and their number remains independent
of the old ceiling. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

def RoomPayment (d r : ℕ) : Prop :=
  ∀ b e, ∃ f g u, ∀ (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
    (C : Chunk d) (n L P s h U : ℕ) (m : List (Stock d)),
    d ≤ n → P ≤ n → d ≤ L → P ≤ L → G.length ≤ L → cycleSpace G ≤ H → SmallSpace H L →
    Supported J H → Responsive J H → 2 ≤ r → s ≤ U →
    Late G H J C P (elementary b (L+s)) r (d+P+1) L s h U →
    ActualLedger G H C (elementary e (L+U)) m →
    ∀ (R : ℕ → ℕ) (p q z : ℕ), Monotone R → s ≤ R p → R q ≤ h →
    let K := elementary g n + 1
    p + Scan.width d (K+z) ≤ q →
    ∃ x y, WindowLeft d p q z x y ∧
      Payment G J C (elementary u (L+U)) (selectionCost f r K (L+s+R x)) (R y) m

/-- The opening is representable on every subset of stock tests.
Only the original projected returns need to be available. -/
def SilentPayment (d r : ℕ) : Prop :=
  ∀ b, ∃ f g, ∀ (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
    (C : Chunk d) (n L P s h U : ℕ) (m : List (Stock d)) (α : Stock d),
    d ≤ n → P ≤ n → d ≤ L → P ≤ L → G.length ≤ L → cycleSpace G ≤ H → SmallSpace H L →
    Supported J H → Responsive J H → 2 ≤ r → s ≤ U →
    Late G H J C P (elementary b (L+s)) r (d+P+1) L s h U →
    α ∈ silentSpace H C.waiting → OfferedList G C 0 C.word.length m →
    Ledger.Paid (J \ C.waiting) α m →
    ∀ (R : ℕ → ℕ) (p q z : ℕ), Monotone R → s ≤ R p → R q ≤ h →
    let K := elementary g n + 1
    p + Scan.width d (K+z) ≤ q →
    ∃ x y, WindowLeft d p q z x y ∧
      let M := selectionCost f r K (L+s+R x)
      Service G C (J \ C.waiting) α 0 C.word.length M (R y) M m

end VASS.Ordinary.Raw.Terminal.Outer
