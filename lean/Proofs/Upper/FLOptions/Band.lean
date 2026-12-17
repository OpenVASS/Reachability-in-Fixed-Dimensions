import Proofs.Upper.FLOptions.Separation

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL.OriginalWords

open Travel Linear Linear.Ordered Linear.Ledger Retain Finset

theorem site_band {d n P D : ℕ} {T U : Finset (Fin d)} {S : Positions d n P}
    {K : Type} [Fintype K] (w : OriginalWords S D T K)
    {x : Stock d} {z : T → ℝ} {m : Fin (n+1) → T → ℝ} {e : Fee d P → ℝ}
    {δ s : ℝ} (hp : Ledger.Paid T x (List.ofFn S.old)) (hs : 0 < s)
    (h : Prices (S.job T x (x+(List.ofFn S.old).sum)) w.steps w.weight z m e (δ*s))
    {l r : ℕ} (hn : r ≤ n)
    (high : ∀ j ∈ T \ U, ∀ k, l ≤ k → k ≤ r → s ≤ physicalStock S x k j)
    {t : ℕ} (hl : l ≤ t) (hr : t < r) (j : Fin d) (hj : j ∈ T \ U) :
    0 ≤ physicalPrice T z m t j - physicalPrice T z m l j ∧
      physicalPrice T z m t j - physicalPrice T z m l j ≤ δ := by
  refine ⟨sub_nonneg.mpr (physicalPrice_mono h.cuts hl j), ?_⟩
  apply le_of_mul_le_mul_right _ hs
  exact w.physical_site_bound hp h (mem_sdiff.mp hj).1 hl (hr.trans_le hn)
    (fun k hk => high j hj k (mem_Icc.mp hk).1 ((mem_Icc.mp hk).2.trans hr.le))

end VASS.Ordinary.Raw.Terminal.Redemption.FL.OriginalWords
