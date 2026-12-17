import Statements.SignedObservation

/-! FE (3.1) and OT (10) with interval weights in [0,1].
Blocks of weight zero include all unused gaps. The last
parameter is the sum of weighted endpoint masses. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer
open Outer.Alphabet Outer.RankSelection

variable {d : ℕ}

inductive Intervals (T : Finset (Fin d)) (M : ℝ) :
    Stock d → List (Stock d) → List (Stock d) → ℝ → Prop
  | block {x p} {α : ℝ} : 0 ≤ α → α ≤ 1 →
      (∀ u, u <+: p → α * mass T (x + u.sum) ≤ M) →
      Intervals T M x p (scaled α p) (α * (mass T x + mass T (x+p.sum)))
  | append {x p q u v A B} :
      Intervals T M x p u A → Intervals T M (x+p.sum) q v B →
      Intervals T M x (p++q) (u++v) (A+B)

def WeightedTotals : Prop :=
  ∃ c, ∀ {d P D a b L : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (Z : Reservation d) (T : Finset (Fin d)) (x : Stock d)
    (p q u : List (Stock d)) (M F : ℝ),
    let V := silentSpace H A.waiting
    cycleSpace G ≤ H → d ≤ D → P ≤ D → Z.width ≤ D+1 →
    Compatible Z G A P L a b → AtCuts G A a b q →
    Share V Z.older T (fees Z.cone) x (allowance p) (allowance Z.deposit)
      Z.credit Z.share Z.limit →
    let β := gap V T x
    Z.credit < β → Budget Z.cone p q → Ledger.Paid T x q → Intervals T M x q u F →
    travel T [u.sum] ≤ F ∧ Budget Z.cone p [u.sum] ∧
    travel Z.older [u.sum] ≤ selectionCost c 3 1 D * (F+β)

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
