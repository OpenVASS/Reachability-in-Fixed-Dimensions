import Proofs.Upper.FLOptions.Shift
import Proofs.Upper.FLOptions.Physical
import Statements.FLPricesRecords

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL.OriginalWords

open Travel Travel.Pricing Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d n P D : ℕ} {T R U : Finset (Fin d)} {S : Positions d n P}
    {K : Type} [Fintype K] (w : OriginalWords S D T K)

noncomputable def records (x : Stock d) (U : Finset (Fin d)) (p : ℕ → Stock d)
    (e : Fee d P → ℝ) (scale : ℕ → ℝ) : PriceRecords d (d+1) n (Tests d P) K where
  time := w.time
  query k := charged S (w.graph (w.time k)) (w.time k) (w.word k)
  map _ := axis
  offset k := FL.offset S e (w.word k)
  multiplicity := w.weight
  scale := scale
  price := p
  sites := U
  stock := physicalStock S x

theorem records_balanced (x : Stock d) (p : ℕ → Stock d) (e : Fee d P → ℝ)
    (scale : ℕ → ℝ) (hu : U ⊆ T) (t : ℕ) (ht : t < n) (i : Fin d) (hi : i ∈ U) :
    physicalStock S x (t+1) i - physicalStock S x t i =
      (w.records x U p e scale).movement t i := by
  rw [w.physicalStock_step x ⟨t,ht⟩ (hu hi)]
  simp only [PriceRecords.movement, records, axis_word, Fin.ext_iff]

theorem records_ready (hv : S.Valid) (hg : BoundUpdates S.graph D)
    (x : Stock d) (p : ℕ → Stock d) (e : Fee d P → ℝ) (scale : ℕ → ℝ) (k : K) :
    ((w.records x U p e scale).query k).Ready (querySize d P D) :=
  charged_ready hv hg (w.subset _) (w.short _) ⟨w.returned k, w.signs k⟩

end VASS.Ordinary.Raw.Terminal.Redemption.FL.OriginalWords
