import Proofs.Upper.FLOptions.Ready
import Proofs.Upper.FLPrices.Precision

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL.OriginalWords

open Matrix Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Finset

variable {d n P D N : ℕ} {T R U : Finset (Fin d)} {S : Positions d n P}
    {x : Stock d} {z : T → ℝ} {m : Fin (n+1) → T → ℝ}
    {e : Fee d P → ℝ} {K : Type} [Fintype K] (w : OriginalWords S D T K)


theorem placed_cost {V : Space d} {a : Fin d → Stock d} {δ C : ℝ}
    {A l r : ℕ} {W : Stretches d} {b : Stock d} {X : Scaling n}
    (hv : ∀ t v, S.offers t v → v ∈ V)
    (ha : ∀ v ∈ V, ∀ j ∈ T, v j = ∑ i ∈ R, a j i * v i)
    (hp : VASS.Linear.Ledger.Paid T x (List.ofFn S.old))
    (h : Prices (S.job T x (x+(List.ofFn S.old).sum)) w.steps w.weight z m e (δ*W.scale))
    (g : Geometry W A b) (hav : Available W U l r) (hx : X.Placement W U l r C)
    (ht : W.tests = T) (hw : W.stock = physicalStock S x) (hr : W.cuts r ≤ n)
    (hd : 0 ≤ δ) (hδ : δ ≤ 1) (hn : W.count*δ ≤ 1) :
    let p := physicalPrice T z m
    let q := removedPrices R U T a p (p (W.cuts l))
    (∑ t ∈ range n, X.weight t * (w.records x U q e X.weight).costAt t) ≤
      ((1+4*d*A : ℕ) : ℝ) := by
  intro p q
  let f := w.records x U q e X.weight
  change (∑ t ∈ range n, f.scale t * f.costAt t) ≤ _
  rw [PriceRecords.cost_by_word]
  simp only [f, records, axis_word]
  push_cast
  exact w.placed_charge hv ha hp h g hav hx ht hw hr hd hδ hn

end VASS.Ordinary.Raw.Terminal.Redemption.FL.OriginalWords
