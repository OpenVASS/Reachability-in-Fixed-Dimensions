import Statements.HardPayment
import Statements.LocalPrivate

/-! The residual payment task needs a component which realizes the
entire projected space. It automatically realizes all its restrictions. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}

/-- A slot realizes every waiting displacement in the ambient space. -/
def FullSlot (G : List (Arc d)) (H : Space d) (W : Finset (Fin d)) :=
  ∃ Z, Slot G Z ∧ (cycleSpace Z.graph).map (mask W) = H.map (mask W)

/-- Every graph retaining the run and its private returns has a full slot. -/
def FullRoute (G : List (Arc d)) (H : Space d) (C : Chunk d) (n : ℕ) :=
  ∀ K, RouteSupport G C.start.pc (C.word.take n) K → FullSlot K H C.waiting

def FullPayment (d r : ℕ) : Prop :=
  ∀ b e, ∃ f g, ∀ (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
    (C : Chunk d) (n L P s h U : ℕ) (m : List (Stock d)),
    d ≤ n → P ≤ n → d ≤ L → P ≤ L → G.length ≤ L → cycleSpace G ≤ H →
    Supported J H → Responsive J H → 2 ≤ r →
    Late G H J C P (elementary b (L+s)) r (d+P+1) L s h U →
    FullRoute G H C C.word.length →
    let E := elementary e (L+U)
    ActualLedger G H C E m → ¬Ledger.FreeOrder (J \ C.waiting) (opening C E) m →
    ∀ (R : ℕ → ℕ) (p q z : ℕ), Monotone R → s ≤ R p → R q ≤ h →
    let K := elementary g n + 1
    p + Scan.width d (K+z) ≤ q →
    ∃ x y, WindowLeft d p q z x y ∧
      Payment G J C E (selectionCost f r K (L+s+R x)) (R y) m

end VASS.Ordinary.Raw.Terminal.Outer
