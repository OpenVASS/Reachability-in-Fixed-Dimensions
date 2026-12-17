import Statements.RecursiveCosts

/-! The guarded word operation on a fixed stock-test set.
All descendants use the same cost function μ. This is needed
when the allowance for a quiet word already includes the
recursive cost of its smaller-test calls. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer
open Outer.Alphabet Outer.RankSelection

variable {d : ℕ}

def QuietOn (G : List (Arc d)) (A : Chunk d) (H : Space d) (T : Finset (Fin d))
    (P D L r c w k : ℕ) (μ R : ℕ → ℕ) :=
  ∀ {a b} {Z : Reservation d} {x} {cs : List (Visit d P)} {α : ℝ},
    Entry G A H Z P D L a b →
    let V := silentSpace H A.waiting
    a ≤ b → Visits G A a (b+1) cs → PoolsAt G A cs → Subcones Z.cone cs →
    cs.length ≤ L+1 → Ledger.Paid T x (moves cs) → Z.Ready G A V T x a b (moves cs) L →
    0 ≤ α → Ledger.Floor T x (moves cs) α → travel T (moves cs) ≤ selectionCost w 3 1 L * α →
    Z.Choice G A V T x a b (moves cs) c (r-1) μ R k 1

def GuardAt (w : ℕ) :=
  ∀ {d P D a b L e r c k : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (Z : Reservation d) (T : Finset (Fin d)) (x : Stock d)
    (cs : List (Visit d P)) (μ R : ℕ → ℕ),
    let V := silentSpace H A.waiting
    Scene G A H L → Entry G A H Z P D L a b →
    3 ≤ r → rankOn H A.waiting + rankOn V T ≤ 2*r → Reservation.Inherited e c (r-1) →
    a ≤ b → Visits G A a (b+1) cs → PoolsAt G A cs → Subcones Z.cone cs →
    cs.length ≤ L+1 → Ledger.Paid T x (moves cs) → Z.Ready G A V T x a b (moves cs) L →
    Monotone μ → Monotone R → (∀ h, 1 ≤ μ h) → (∀ h, P+visitCap d P P ≤ μ h) →
    (∀ h, selectionCost e 3 1 (expanded L + expanded L * Store.width h) ≤ μ h) →
    QuietOn G A H T P D (expanded L) r c w k μ R →
    Z.Choice G A V T x a b (moves cs) c (r-1) μ R
      (testCost d k (Fintype.card (Letter d P))) (L+1)

def VariableGuard : Prop := ∃ w, GuardAt w

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
