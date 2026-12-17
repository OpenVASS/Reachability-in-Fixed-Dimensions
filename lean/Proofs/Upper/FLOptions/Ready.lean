import Proofs.Upper.FLOptions.Prepared
import Proofs.Upper.FLOptions.Placed

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL.OriginalWords

open Travel.Pricing Matrix Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Finset

variable {d n P D N : ℕ} {T R U : Finset (Fin d)} {S : Positions d n P}
    {x : Stock d} {z : T → ℝ} {m : Fin (n+1) → T → ℝ}
    {e : Fee d P → ℝ} {K : Type} [Fintype K] (w : OriginalWords S D T K)


theorem placed_prepared {F : Data} (hS : S.Valid) (hg : BoundUpdates S.graph D) {V : Space d} {a : Fin d → Stock d} {δ C : ℝ}
    {A l r : ℕ} {W : Stretches d} {b : Stock d} {X : Scaling n}
    (hv : ∀ t v, S.offers t v → v ∈ V)
    (ha : ∀ v ∈ V, ∀ j ∈ T, v j = ∑ i ∈ R, a j i * v i)
    (hp : VASS.Linear.Ledger.Paid T x (List.ofFn S.old))
    (h : Prices (S.job T x (x+(List.ofFn S.old).sum)) w.steps w.weight z m e (δ*W.scale))
    (g : Geometry W A b) (hav : Available W U l r) (hx : X.Placement W U l r C)
    (ht : W.tests = T) (hw : W.stock = physicalStock S x) (hr : W.cuts r ≤ n)
    (hd : 0 ≤ δ) (hs : d * δ * D ≤ 1/2) (hru : R ⊆ U)
    (hf : 1 ≤ F.space) (hl : F.entry = querySize d P D)
    (hc : d+1 ≤ F.counters) (hwid : d < F.width)
    (hm : ∀ k, (charged S (w.graph (w.time k)) (w.time k) (w.word k)).Small F.size)
    (hok : ∀ k u, S.accepts (w.time k) u → u.length ≤ F.power*(w.word k).length →
        0 ≤ physicalPairing S T (physicalPrice T z m) e (w.time k) u) :
    let p := physicalPrice T z m
    (w.records x U (removedPrices R U T a p (p (W.cuts l))) e X.weight).Prepared F := by
  have hu : U ⊆ T := ht ▸ hav.subset
  have high : ∀ j ∈ T \ U, ∀ k, W.cuts l ≤ k → k ≤ W.cuts r →
      W.scale ≤ physicalStock S x k j := by
    rw [← ht, ← hw]
    exact hav.removed
  intro p
  refine w.prepared hS hg _ _ _ _ hu hp ?_ (fun _ _ hi => removedPrices_off hru hi)
    hwid hf hl hc hm ?_
  · intro t
    exact sum_nonneg fun i hi => ite_nonneg (X.nonneg i hi) le_rfl
  intro k hk
  obtain ⟨h1,h2⟩ := hx.pos_inside hk
  refine shifted_floor (t := w.time k) (w := w.word k) (p := p) (p₀ := p (W.cuts l)) hS hg hv (w.subset (w.time k)) ⟨w.returned k, w.signs k⟩ hu ha hd hs ?_ h.fees (hok k)
  intro j hj
  obtain ⟨h0,hj'⟩ := w.site_band hp g.positive h hr high h1 h2 j hj
  exact (abs_of_nonneg h0).le.trans hj'

end VASS.Ordinary.Raw.Terminal.Redemption.FL.OriginalWords
