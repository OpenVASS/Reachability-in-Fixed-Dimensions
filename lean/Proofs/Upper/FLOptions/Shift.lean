import Proofs.Upper.FLOptions.Floor
import Proofs.Upper.FLTransfer.Redistribute

/-! The price shift for deleted coordinates costs at most half
a unit per edge of a substitute. The other half is available for
rounding. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Travel Travel.Pricing Linear Linear.Ordered Linear.Ledger Linear.Grouping Retain Matrix
open scoped Classical

variable {d D n P r : ℕ} {S : Positions d n P} {t : Fin n} {G w : List (Arc d)}
    {y : List (Arc (d+1))} {T R : Finset (Fin d)}

theorem shifted_test {V : Space d} {U : Finset (Fin d)}
    (hg : BoundUpdates S.graph D) (hv : ∀ t v, S.offers t v → v ∈ V)
    (hut : U ⊆ T) {a : Fin d → Stock d}
    (ha : ∀ v ∈ V, ∀ j ∈ T, v j = ∑ i ∈ R, a j i * v i)
    {p : ℕ → Stock d} {p₀ : Stock d} {δ : ℝ}
    (hδ : 0 ≤ δ) (hs : d * δ * D ≤ 1/2)
    (hp : ∀ j ∈ T \ U, |p t j - p₀ j| ≤ δ) (hw : S.accepts t w) :
    (∑ i ∈ T, p t i * liftRow (effect w) i) - 1/2 * w.length ≤
      removedPrices R U T a p p₀ t ⬝ᵥ liftRow (effect w) := by
  have he := removedPrices_pairing_lower (B := (D : ℝ) * w.length) hut
    (ha _ (hv t _ hw.offer)) hδ (by positivity) hp (fun j _ => movement_bound hg hw j)
  refine le_trans (sub_le_sub_left ?_ _) he
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)

theorem shifted_floor {V : Space d} {U : Finset (Fin d)}
    {B : ℕ} (hS : S.Valid) (hg : BoundUpdates S.graph D)
    (hv : ∀ t v, S.offers t v → v ∈ V)
    (hG : G ⊆ S.graph) (hw : (short S G).accepts t w)
    (hut : U ⊆ T) {a : Fin d → Stock d}
    (ha : ∀ v ∈ V, ∀ j ∈ T, v j = ∑ i ∈ R, a j i * v i)
    {p : ℕ → Stock d} {p₀ : Stock d} {δ : ℝ}
    (hδ : 0 ≤ δ) (hs : d * δ * D ≤ 1/2)
    (hp : ∀ j ∈ T \ U, |p t j - p₀ j| ≤ δ)
    {e : Fee d P → ℝ} (he : 0 ≤ e)
    (hok : ∀ u : List (Arc d), S.accepts t u → u.length ≤ B * w.length →
      0 ≤ (∑ i ∈ T, p t i * liftRow (effect u) i) + offset S e u) :
    TestFloor (charged S G t w) axis (removedPrices R U T a p p₀ t) (offset S e w) (1/2) B :=
  charged_floor hS hG hw he _ _ hok fun _ hu =>
    shifted_test hg hv hut ha hδ hs hp hu

end VASS.Ordinary.Raw.Terminal.Redemption.FL
