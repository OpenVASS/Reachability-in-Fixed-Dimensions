import Statements.ProjectionRanks
import Statements.StockLedger

/-! Agreement of stock tests and settlement of the outside account in HR (5).
The old and new words may have different lengths. Each withdrawal is charged
its exact absolute variation. A return can have a larger booked allowance. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Linear Linear.Ordered Linear.Grouping Linear.Ledger

def Determines {d : ℕ} (H : Space d) (R D : Finset (Fin d)) :=
  ∀ x ∈ H, ∀ y ∈ H, (∀ i ∈ R, x i = y i) → ∀ i ∈ D, x i = y i

def Exchanges {d : ℕ} (H : Space d) (R : Finset (Fin d)) :=
  List.Forall₂ (fun (x y : Stock d) => x ∈ H ∧ y ∈ H ∧ ∀ i ∈ R, x i = y i)

/-- The obligations are listed in pairs, independently of the positions at
which they settle. This records the total and variation clauses of HR (5). -/
def Account {d : ℕ} (H : Space d) (R : Finset (Fin d))
    (p q : List (Stock d)) :=
  ∃ u v, Exchanges H R u v ∧ Preserves (p++u) (q++v)

def TestRedemption : Prop :=
  ∀ {d : ℕ} (H : Space d) (R D : Finset (Fin d)), R ⊆ D →
    (rankOn H R = rankOn H D ↔ Determines H R D) ∧
    (rankOn H R = rankOn H D →
      ∀ (x : Stock d) (p q : List (Stock d)),
        Account H R p q → Paid R x q → FreeOrder (D \ R) x p →
        Paid D x q ∧ (∀ i ∈ D, q.sum i = p.sum i ∧ expense q i ≤ expense p i) ∧
          (Supported D H → Preserves p q))

end VASS.Ordinary.Raw.Terminal.Redemption
