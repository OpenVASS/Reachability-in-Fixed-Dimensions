import Statements.EvenOptimization

/-! OT §3. The common-price estimate charges the absolute
value of the *total* signed observation. Control that total
directly, including the contribution on the current tests.
For a weighted family the latter is bounded by its endpoints. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer
open Outer.Alphabet Outer.RankSelection

variable {d : ℕ}

def Column {B : ℕ} (V : Space d) (J : Letter d B) (P : ℕ) (v : Stock d) :=
  v ∈ V ∧ J.admits v ∧
    ∃ a : Fin d → ℤ, (∀ i, (a i).natAbs ≤ columnBound d P) ∧ liftRow a = v

def VisitColumns : Prop :=
  ∀ {d P a b B : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (J : Letter d B) (cs : List (Visit d P)),
    cycleSpace G ≤ H → Visits G A a b cs → Subcones J cs →
    ∀ i, a ≤ i → i < b → ∀ v, OfferedAt G A i v →
      Conic (Column (silentSpace H A.waiting) J P) v

def SignedObservation : Prop :=
  ∃ c, ∀ {d P D : ℕ} (V : Space d) (Z : Reservation d) (T : Finset (Fin d))
    (x z : Stock d) (p : List (Stock d)),
    d ≤ D → P ≤ D → Z.width ≤ D+1 →
    Share V Z.older T (fees Z.cone) x (allowance p) (allowance Z.deposit)
      Z.credit Z.share Z.limit →
    let β := gap V T x
    Z.credit < β → Conic (Column V Z.cone P) z → Budget Z.cone p [z] →
    travel Z.older [z] ≤ selectionCost c 3 1 D * (travel T [z] + β)

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
