import Statements.LowFace

/-! A vector in the silent space has a common weak sign on the omitted
coordinates, up to the cost of a section of the retained ones. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

def SideSign : Prop :=
  ∃ c, ∀ {d L : ℕ} (H : Space d) (W T S : Finset (Fin d)),
    let K := silentSpace H W
    SmallSpace H L → S ⊆ T → rankOn K S + 1 = rankOn K T →
    (∃ b ∈ silentSpace K S, ∀ i ∈ T \ S, 0 < b i) →
    ∀ z ∈ K,
      (∀ i ∈ T \ S, -(elementary c (d+L) : ℝ) * mass S (variation z) ≤ z i) ∨
      (∀ i ∈ T \ S, z i ≤ (elementary c (d+L) : ℝ) * mass S (variation z))

end VASS.Ordinary.Raw.Terminal.Redemption
