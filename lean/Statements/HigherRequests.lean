import Statements.RankDefect

/-! The uniform remainder starts at predecessor index four. The
predecessor-three case can be discharged by the eight-counter ledger. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}

/-- A single scale interval with its actual lower and upper endpoint
allowances. The chosen width uses only the original data n. -/
def Priced (G : List (Arc d)) (J : Finset (Fin d)) (C : Chunk d)
    (n L r s h U c g : ℕ) :=
  ∀ (R : ℕ → ℕ) (p q z : ℕ), Monotone R → s ≤ R p → R q ≤ h →
    let K := elementary g n + 1
    p + Scan.width d (K+z) ≤ q →
    ∃ x y, WindowLeft d p q z x y ∧
      Reply G J C (selectionCost c r K (L+s+U)) (selectionCost c r K (L+R x)) (R y)

def HigherRequests : Prop :=
  ∀ b, ∃ c g, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
      (C : Chunk d) (n L r s h U : ℕ),
    4 ≤ r → d ≤ n → d ≤ L → G.length ≤ L → BoundUpdates G L → cycleSpace G ≤ H →
    Supported J H → Responsive J H → elementary b (L+s) < h →
    Origin G H J C n L r (elementary b (L+s)) → HardPiece G H J C n L r s h U →
    Priced G J C n L r s h U c g

end VASS.Ordinary.Raw.Terminal.Outer
