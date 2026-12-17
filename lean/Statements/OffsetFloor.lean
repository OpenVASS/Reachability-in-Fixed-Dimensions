import Statements.ExactOpening

/-! FE (4.2) and HR (7)–(10). The distance term controls
the cost of ignoring an undetermined affine offset. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Outer Outer.RankSelection

variable {d : ℕ}

def Roof (T : Finset (Fin d)) (x : Stock d) (m : List (Stock d)) (b : ℝ) :=
  ∀ p, p <+: m → mass T (x+p.sum) ≤ b

def RankFloor (V : Space d) (T : Finset (Fin d)) (x : Stock d) (m : List (Stock d)) (b : ℝ) :=
  ∀ R ⊆ T, rankOn V R = rankOn V T → Ledger.Floor R x m b

def OffsetEstimate : Prop :=
  ∃ u, ∀ {d L : ℕ} (V : Space d) (T R : Finset (Fin d)) (x : Stock d),
    SmallKernel V L → R ⊆ T → rankOn V R = rankOn V T → (∀ i ∈ T, 0 ≤ x i) →
    let K := elementary u (d+L)+2
    mass T x ≤ (K : ℝ) * (mass R x + gap V T x)

def OffsetFloor : Prop :=
  ∃ u, ∀ {d L F : ℕ} (V : Space d) (T : Finset (Fin d)) (x : Stock d)
    (m : List (Stock d)) (α : ℝ),
    SmallKernel V L → (∀ v ∈ m, v ∈ V) → Ledger.Paid T x m →
    0 < α → Ledger.Floor T x m α → travel T m ≤ (F : ℝ)*α →
    let K := elementary u (d+L)+2
    let B := (2*K*(1+2*F) : ℕ)
    (∃ b > 0, RankFloor V T x m b ∧ Roof T x m (B*b) ∧ travel T m ≤ B*b) ∨
      (0 < gap V T x ∧ Ledger.Floor T x m (gap V T x) ∧
        Roof T x m (B*gap V T x) ∧ travel T m ≤ B*gap V T x)

def VanishingGap : Prop :=
  ∀ {d : ℕ} (V : Space d) (T : Finset (Fin d)) (x : Stock d),
    gap V T x = 0 ↔ Represents V T x

end VASS.Ordinary.Raw.Terminal.Redemption
