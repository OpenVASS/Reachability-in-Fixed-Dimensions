import Proofs.Upper.FLOptions.Records

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL.OriginalWords

open Travel Travel.Pricing Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d n P D : ℕ} {T R U : Finset (Fin d)} {S : Positions d n P}
    {K : Type} [Fintype K] (w : OriginalWords S D T K)


theorem prepared {A : Data} (hv : S.Valid) (hg : BoundUpdates S.graph D)
    (x : Stock d) (p : ℕ → Stock d) (e : Fee d P → ℝ) (scale : ℕ → ℝ)
    (hu : U ⊆ T) (hp : Ledger.Paid T x (List.ofFn S.old))
    (hs : 0 ≤ scale) (ho : ∀ t i, i ∉ U → p t i = 0)
    (hw : d < A.width) (hf : 1 ≤ A.space) (hl : A.entry = querySize d P D)
    (hc : d+1 ≤ A.counters)
    (hm : ∀ k, ((w.records x U p e scale).query k).Small A.size)
    (ht : ∀ k, 0 < scale (w.time k) →
      TestFloor ((w.records x U p e scale).query k) axis (p (w.time k))
        (FL.offset S e (w.word k)) (1/2) A.power) :
    (w.records x U p e scale).Prepared A := by
  have hr (k) : ((w.records x U p e scale).query k).Ready A.entry := by
    rw [hl]
    exact w.records_ready hv hg x p e scale k
  have hb (k) : Pricing.Limited ((w.records x U p e scale).query k).graph axis A.entry := by
    intro i a ha
    have hle : D ≤ A.entry := by rw [hl]; unfold querySize pricedSize; omega
    exact (axis_limited (t := w.time k) (w := w.word k) hg (w.subset (w.time k)) i a ha).trans hle
  refine ⟨hw, hf, w.nonneg, hs, ?_, ho, hr, hb, ?_, hm, ?_, w.records_balanced x p e scale hu⟩
  · intro t _ i hi
    exact hp _ (List.take_prefix t _) i (hu hi)
  · intro k
    exact (Finset.card_le_univ _).trans (by simpa using hc)
  · intro k hk
    exact ⟨hr k, hb k, ht k hk⟩

end VASS.Ordinary.Raw.Terminal.Redemption.FL.OriginalWords
