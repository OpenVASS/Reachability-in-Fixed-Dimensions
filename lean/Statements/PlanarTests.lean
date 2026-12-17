import Statements.TestRedemption
import Statements.StockService

/-! A nonnegative stock in the movement space needs at most two tests
on a planar projection. The selected sites keep this invariant at every cut. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection Outer

def Sufficient {d : ℕ} (H : Space d) (R T : Finset (Fin d)) :=
  ∀ z ∈ H, (∀ i ∈ R, 0 ≤ z i) → ∀ i ∈ T, 0 ≤ z i

def PlanarTests : Prop :=
  ∀ {d : ℕ} (H : Space d) (T : Finset (Fin d)),
    rankOn H T ≤ 2 → (∃ z ∈ H, Available T z) →
    ∃ R ⊆ T, R.card ≤ 2 ∧ (T.Nonempty → R.Nonempty) ∧ Sufficient H R T

def ServiceTransfer : Prop :=
  ∀ {d a b M h N : ℕ} {G : List (Arc d)} {C : Chunk d} {H : Space d}
    {R T : Finset (Fin d)} {x : Stock d} {m : List (Stock d)},
    cycleSpace G ≤ H → x ∈ silentSpace H C.waiting →
    Sufficient (silentSpace H C.waiting) R T →
    Service G C R x a b M h N m → Service G C T x a b M h N m

end VASS.Ordinary.Raw.Terminal.Redemption
