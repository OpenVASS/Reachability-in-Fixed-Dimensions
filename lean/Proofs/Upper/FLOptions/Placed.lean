import Proofs.Upper.FLOptions.Error

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL.OriginalWords

open Matrix Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Finset

variable {d n P D N : ℕ} {T R U : Finset (Fin d)} {S : Positions d n P}
    {x : Stock d} {z : T → ℝ} {m : Fin (n+1) → T → ℝ}
    {e : Fee d P → ℝ} {K : Type} [Fintype K] (w : OriginalWords S D T K)


theorem placed_charge {V : Space d} {a : Fin d → Stock d} {δ C : ℝ}
    {A l r : ℕ} {W : Stretches d} {b : Stock d} {X : Scaling n}
    (hv : ∀ t v, S.offers t v → v ∈ V)
    (ha : ∀ v ∈ V, ∀ j ∈ T, v j = ∑ i ∈ R, a j i * v i)
    (hp : VASS.Linear.Ledger.Paid T x (List.ofFn S.old))
    (h : Prices (S.job T x (x+(List.ofFn S.old).sum)) w.steps w.weight z m e (δ*W.scale))
    (g : Geometry W A b) (hav : Available W U l r) (hx : X.Placement W U l r C)
    (ht : W.tests = T) (hw : W.stock = physicalStock S x) (hr : W.cuts r ≤ n)
    (hd : 0 ≤ δ) (hδ : δ ≤ 1) (hn : W.count*δ ≤ 1) :
    let p := physicalPrice T z m
    (∑ k, X.weight (w.time k) * w.weight k *
      (removedPrices R U T a p (p (W.cuts l)) (w.time k) ⬝ᵥ liftRow (effect (w.word k)) +
        e ⬝ᵥ (w.steps k).pay)) ≤ 1 + 4*d*(A:ℝ) := by
  have hu : U ⊆ T := ht ▸ hav.subset
  have high : ∀ j ∈ T \ U, ∀ k, W.cuts l ≤ k → k ≤ W.cuts r →
      W.scale ≤ physicalStock S x k j := by
    rw [← ht, ← hw]
    exact hav.removed
  have he := placed_error g hav hx (physicalPrice T z m) (physicalPrice_mono h.cuts) hd
    (fun t hl hr' j hj => w.site_band hp g.positive h hr high hl hr' j (by rwa [← ht]))
  rw [ht, hw] at he
  exact w.scaled_physical hu hv ha hp h _ X.weight g.positive (Nat.cast_nonneg _)
    (fun t => (hx.weight_le (t := t) g.positive).2) hδ hn he

end VASS.Ordinary.Raw.Terminal.Redemption.FL.OriginalWords
