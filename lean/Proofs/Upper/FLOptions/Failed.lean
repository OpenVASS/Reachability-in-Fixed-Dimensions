import Proofs.Upper.FLOptions.Peaks
import Proofs.Upper.FLOptions.Size
import Proofs.Upper.FLOptions.Fraction
import Proofs.Upper.FLStretches.Conclusion

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL.OriginalWords

open Travel.Pricing Linear.Selection Matrix Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Finset

variable {d n P D N : ℕ} {T R U : Finset (Fin d)} {S : Positions d n P}
    {x : Stock d} {z : T → ℝ} {m : Fin (n+1) → T → ℝ}
    {e : Fee d P → ℝ} {K : Type} [Fintype K] (w : OriginalWords S D T K)




include w in
theorem failed_peak_bound {V : Space d} {a : Fin d → Stock d} {s : ℝ}
    {A C M : ℕ} {b : Stock d}
    (hh : ArbitraryHigh)
    (plan : PricePlan (d+1) (d+1) d (Fintype.card (Tests d P)) (querySize d P D) C)
    (hS : S.Valid) (hg : BoundUpdates S.graph D)
    (hv : ∀ t v, S.offers t v → v ∈ V)
    (ha : ∀ v ∈ V, ∀ j ∈ T, v j = ∑ i ∈ R, a j i * v i)
    (hp : VASS.Linear.Ledger.Paid T x (List.ofFn S.old))
    (hR : R ⊆ T) (hs : 0 < s)
    (hN : N = stretchBound d A (PriceRecords.peakCoeff d (querySize d P D) A C) d)
    (hm : 8*(N+1)*(N+1+d*D)+N+3 ≤ M) :
    FailedPeakBound S T R x s b A (PriceRecords.peakCoeff d (querySize d P D) A C) M := by
  subst N
  intro first last ho hint hf W ht hb hc hw hscale hr g sep
  let r := w.records x T 0 0 0
  obtain ⟨B, hB⟩ := size_witness r.query
  obtain ⟨E, hE, hlen⟩ := PriceRecords.exists_precision r hs
  obtain ⟨z,m,e,h,hok,jump⟩ := w.requests hp hR first last (fun i => (hint i).2)
    (s / M) (pricePower C E B) hf
  obtain ⟨hd, hδ, hn, hsmall, heq⟩ := fraction_bounds hm s
  rw [heq, ← hscale] at h
  rw [← hscale] at hlen
  nth_rw 1 [← hc] at hn
  exact w.peak_estimate hh plan hS hg hv ha hp h g ht hb hw hr.le hd hsmall hδ hn hE
    hlen hB hok ho sep jump

end VASS.Ordinary.Raw.Terminal.Redemption.FL.OriginalWords
