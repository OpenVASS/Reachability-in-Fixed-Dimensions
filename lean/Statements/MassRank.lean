import Statements.TestRedemption
import Statements.OmitTests
import Statements.Equations

/-! For a nonnegative stock in the silent space, a subset preserving
projected rank retains a uniform fraction of the total stock. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger

def MassRank : Prop :=
  ∃ c, ∀ {d L : ℕ} (H : Space d) (W T R : Finset (Fin d)) (x : Stock d),
    SmallSpace H L → R ⊆ T → x ∈ silentSpace H W → (∀ i ∈ T, 0 ≤ x i) →
    rankOn (silentSpace H W) R = rankOn (silentSpace H W) T →
    mass T x ≤ (elementary c (d+L) : ℝ) * mass R x

end VASS.Ordinary.Raw.Terminal.Redemption
