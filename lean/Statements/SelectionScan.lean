import Statements.SelectionPart
import Statements.PlanarScan

/-! Combining the higher projected ranks and the planar stock rule.
Each part can use its own rule with a common iteration allowance.
The silent and projected ranks add to the common dimension. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d c k l p q r L M V₀ h s U B E D S N X K z a b : ℕ} {G w u v : List (Arc d)}
    {x y : Config d} {J W V : Finset (Fin d)} {A : Chunk d} {H : Space d}
    {t : List (Site d)} {Z : MovementPlan d} {m : List (MovementPlan d)}
    {cs : List (Chunk d)} {R C : ℕ → ℕ}

def Selectable (H : Space d) (J : Finset (Fin d)) (L r k : ℕ) (A : Chunk d) :=
  (Compressible (silentSpace H A.waiting) (J \ A.waiting) ∨
    dimension (silentSpace H A.waiting) ≤ 2) ∨
    rankOn H A.waiting ≤ r ∨ (rankOn H A.waiting ≤ r+1 ∧ L+d+1 ≤ k)

def SelectionScan : Prop :=
  ∃ c, ∀ {d l : ℕ} (F : Journey d) (A : Middle d) (T : Track d l)
    (J W V : Finset (Fin d)) (H : Space d) (L P U : ℕ) (R : ℕ → ℕ) (p q z r k : ℕ),
    d ≤ L → P ≤ L → l ≤ L+1 → Used F L → cycleSpace F.graph ≤ H → Supported J H →
    W ⊆ J → V ⊆ J → A.Cut F W V (R p) (R q) U →
    T.Realizes F.graph A.first A.middle A.last H P → 2 ≤ r → 1 ≤ k →
    (∀ C ∈ A.left, Selectable H J F.graph.length r k C) → (∀ C ∈ A.right, Selectable H J F.graph.length r k C) →
    Monotone R → p + Scan.width d (scanCost d + z) ≤ q →
    ∃ x y, WindowLeft d p q z x y ∧
      HasScan F H J W V T P (selectionCost c r k (L+R x)) (R y)
        (selectionCost c r k (L+R p+U))

def RankAllowance (D L d r k : ℕ) := D ≤ r+3 ∨ (D ≤ r+4 ∧ L+d+1 ≤ k)

def RankScan : Prop :=
  ∃ c, ∀ {d l : ℕ} (F : Journey d) (A : Middle d) (T : Track d l)
    (J W V : Finset (Fin d)) (H : Space d) (L P U : ℕ) (R : ℕ → ℕ) (p q z r k : ℕ),
    d ≤ L → P ≤ L → l ≤ L+1 → Used F L → cycleSpace F.graph ≤ H → Supported J H →
    W ⊆ J → V ⊆ J → A.Cut F W V (R p) (R q) U →
    T.Realizes F.graph A.first A.middle A.last H P → 2 ≤ r → 1 ≤ k →
    RankAllowance (dimension H) F.graph.length d r k →
    Monotone R → p + Scan.width d (scanCost d + z) ≤ q →
    ∃ x y, WindowLeft d p q z x y ∧
      HasScan F H J W V T P (selectionCost c r k (L+R x)) (R y)
        (selectionCost c r k (L+R p+U))

end VASS.Ordinary.Raw.Terminal
