import Statements.LicensedStops

/-! Movement selection on the two sweeps at a common scale.
For a common space of rank at most five, the projected and
silent rank tests cover every peak part. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d l p q r L M V₀ h s U B E D S N X K z a b : ℕ} {G w u v : List (Arc d)}
    {x y : Config d} {J W V : Finset (Fin d)} {A : Chunk d} {H : Space d}
    {t : List (Site d)} {Z : MovementPlan d} {m : List (MovementPlan d)}
    {cs : List (Chunk d)} {R C : ℕ → ℕ}

def PlanarParts (H : Space d) (J : Finset (Fin d)) (cs : List (Chunk d)) :=
  ∀ A ∈ cs, (Compressible (silentSpace H A.waiting) (J \ A.waiting) ∨ rankOn H A.waiting ≤ 2) ∨
    dimension (silentSpace H A.waiting) ≤ 2

def scanCost (d : ℕ) := (d+d)*StockPath.contactCost d

def PlanarScan : Prop :=
  ∃ a b, ∀ {d l : ℕ} (F : Journey d) (A : Middle d) (T : Track d l)
    (J W V : Finset (Fin d)) (H : Space d) (L P U : ℕ) (R : ℕ → ℕ) (p q z : ℕ),
    d ≤ L → P ≤ L → l ≤ L+1 → Used F L → cycleSpace F.graph ≤ H → Supported J H →
    W ⊆ J → V ⊆ J → A.Cut F W V (R p) (R q) U →
    T.Realizes F.graph A.first A.middle A.last H P →
    PlanarParts H J A.left → PlanarParts H J A.right →
    Monotone R → p + Scan.width d (scanCost d + z) ≤ q →
    ∃ x y, WindowLeft d p q z x y ∧
      HasScan F H J W V T P (elementary a (L+R x)) (R y) (elementary b (L+R p+U))

def RankFiveScan : Prop :=
  ∃ a b, ∀ {d l : ℕ} (F : Journey d) (A : Middle d) (T : Track d l)
    (J W V : Finset (Fin d)) (H : Space d) (L P U : ℕ) (R : ℕ → ℕ) (p q z : ℕ),
    d ≤ L → P ≤ L → l ≤ L+1 → Used F L → cycleSpace F.graph ≤ H → Supported J H →
    W ⊆ J → V ⊆ J → A.Cut F W V (R p) (R q) U →
    T.Realizes F.graph A.first A.middle A.last H P → dimension H ≤ 5 →
    Monotone R → p + Scan.width d (scanCost d + z) ≤ q →
    ∃ x y, WindowLeft d p q z x y ∧
      HasScan F H J W V T P (elementary a (L+R x)) (R y) (elementary b (L+R p+U))

end VASS.Ordinary.Raw.Terminal
