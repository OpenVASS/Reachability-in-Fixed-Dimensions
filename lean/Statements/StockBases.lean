import Statements.VariableGuard

/-! Exits from the recursion on stock tests. Low projected rank
uses the light word theorem. With at least two projected
directions, a quiet word either admits a direct solution or
needs the earlier visits rule at positive affine distance. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer
open Outer.Alphabet Outer.RankSelection

variable {d : ℕ}

def BaseAt (r c f B : ℕ) :=
  ∀ {d D L a b P : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (Z : Reservation d) (T : Finset (Fin d)) (x : Stock d)
    (cs : List (Visit d P)) (R : ℕ → ℕ),
    Scene G A H L → Entry G A H Z P D L a b →
    let V := silentSpace H A.waiting
    rankOn H A.waiting + rankOn V T ≤ 2*r → rankOn V T ≤ 1 →
    a ≤ b → Visits G A a (b+1) cs → PoolsAt G A cs → cs.length ≤ L+1 →
    Ledger.Paid T x (moves cs) → Z.Ready G A V T x a b (moves cs) L → Monotone R →
    Z.Choice G A V T x a b (moves cs) c (r-1)
      (fun h => selectionCost f 3 1 (L+h)) R (selectionCost B 3 1 D) 1

def QuietExit (r c f B w t : ℕ) :=
  ∀ {d D L a b P : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (Z : Reservation d) (T : Finset (Fin d)) (x : Stock d)
    (cs : List (Visit d P)) (α : ℝ) (R : ℕ → ℕ),
    Scene G A H L → Entry G A H Z P D L a b →
    let V := silentSpace H A.waiting
    rankOn H A.waiting + rankOn V T ≤ 2*r → 2 ≤ rankOn V T →
    a ≤ b → Visits G A a (b+1) cs → PoolsAt G A cs → cs.length ≤ L+1 →
    Ledger.Paid T x (moves cs) → Z.Ready G A V T x a b (moves cs) L →
    0 ≤ α → Ledger.Floor T x (moves cs) α → travel T (moves cs) ≤ selectionCost w 3 1 L * α →
    Monotone R →
    let β := gap V T x
    Z.Choice G A V T x a b (moves cs) c (r-1)
      (fun h => selectionCost f 3 1 (L+h)) R (selectionCost B 3 1 D) 1 ∨
    (0 < β ∧ Roof T x (moves cs) (selectionCost t 3 1 L * β) ∧
      travel T (moves cs) ≤ selectionCost t 3 1 L * β)

def StockBases : Prop :=
  ∀ s, ∃ B, ∀ w, ∃ t, ∀ e u, ∃ f c₀, ∀ r c, 3 ≤ r → c₀ ≤ c →
    Joint e c (r-1) → LongAt After r c u s →
    BaseAt r c f B ∧ QuietExit r c f B w t

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
