import Proofs.Upper.FLOptions.Cost
import Proofs.Upper.FLPrices.Common
import Proofs.Upper.FLScaling.Stretches

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL.OriginalWords

open Travel.Pricing Linear.Selection Matrix Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Finset

variable {d n P D N : ℕ} {T R U : Finset (Fin d)} {S : Positions d n P}
    {x : Stock d} {z : T → ℝ} {m : Fin (n+1) → T → ℝ}
    {e : Fee d P → ℝ} {K : Type} [Fintype K] (w : OriginalWords S D T K)



theorem peak_estimate {V : Space d} {a : Fin d → Stock d} {δ : ℝ}
    {A C E M : ℕ} {W : Stretches d} {b : Stock d} {first last : Fin N → ℕ}
    (hh : ArbitraryHigh)
    (plan : PricePlan (d+1) (d+1) d (Fintype.card (Tests d P)) (querySize d P D) C)
    (hS : S.Valid) (hg : BoundUpdates S.graph D)
    (hv : ∀ t v, S.offers t v → v ∈ V)
    (ha : ∀ v ∈ V, ∀ j ∈ T, v j = ∑ i ∈ R, a j i * v i)
    (hp : VASS.Linear.Ledger.Paid T x (List.ofFn S.old))
    (h : Prices (S.job T x (x+(List.ofFn S.old).sum)) w.steps w.weight z m e (δ*W.scale))
    (g : Geometry W A b) (ht : W.tests = T) (hb : W.basis = R)
    (hw : W.stock = physicalStock S x) (hr : W.cuts W.count ≤ n)
    (hd : 0 ≤ δ) (hs : d * δ * D ≤ 1/2) (hδ : δ ≤ 1) (hn : W.count*δ ≤ 1)
    (hE : 1 ≤ E)
    (hlen : (∑ k, w.weight k * (charged S (w.graph (w.time k)) (w.time k) (w.word k)).word.length) ≤ E*W.scale)
    (hm : ∀ k, (charged S (w.graph (w.time k)) (w.time k) (w.word k)).Small M)
    (hok : ∀ k u, S.accepts (w.time k) u → u.length ≤ pricePower C E M*(w.word k).length →
        0 ≤ physicalPairing S T (physicalPrice T z m) e (w.time k) u)
    (ho : OrderedIntervals first last) (sep : PeakSeparation W first last)
    (jump : ∀ l i, i ∈ testedRows T R → 4 ≤ ∑ t ∈ requestCuts (first l) (last l), m t i) :
    PeakEstimate W n (PriceRecords.peakCoeff d (querySize d P D) A C) := by
  intro U l r hav X I hne hI _ F G hF hG hx he
  have hend := (g.cuts_mono hav.ends le_rfl).trans hr
  have hru : R ⊆ U := hb ▸ hav.retains
  have hut : U ⊆ T := ht ▸ hav.subset
  have ready := w.placed_prepared (F := Data.initial (d+1) d (querySize d P D) C E M)
    hS hg hv ha hp h g hav hx ht hw hend hd hs hru le_rfl rfl le_rfl
    (Nat.lt_succ_self _) hm hok
  have hold := w.physical_jump_charge hp h
  refine PriceRecords.common_peaks (Γ := δ * W.scale) (p := physicalPrice T z m) hh plan ready hE hlen g hav hr hne hI hF hG hx he
    rfl rfl hw.symm (physicalPrice_mono h.cuts) (removedPrices_mono (physicalPrice_mono h.cuts))
    ?_ (by rw [ht, hw]; exact hold) (mul_le_of_le_one_left g.positive.le hδ)
    (w.placed_cost hv ha hp h g hav hx ht hw hend hd hδ hn) ?_
  · intro t _ _ i hi
    exact (removedPrices_diff hi).le
  intro i hi u _ v hv' huv
  rw [hb] at hi
  exact separated_charge (z := z) a _ hru hut h.cuts ho sep jump hi huv
    ((mem_Ico.mp (hI hv')).2.trans_le hav.ends)

end VASS.Ordinary.Raw.Terminal.Redemption.FL.OriginalWords
