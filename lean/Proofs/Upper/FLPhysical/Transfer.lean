import Proofs.Upper.FLPhysical.Charge
import Proofs.Upper.FLTransfer.Redistribute

/-! FL §3.1. Sum the change in pairing by removed site and then by
position. All words at one position have the same price and scale. -/
namespace VASS.Ordinary.Raw.Terminal.Redemption.FL.OriginalWords

open Matrix Travel VASS.Linear VASS.Linear.Ordered VASS.Linear.Grouping VASS.Linear.Ledger Retain Finset

variable {d n P D : ℕ} {T R U : Finset (Fin d)} {S : Positions d n P}
    {K : Type} [Fintype K] (w : OriginalWords S D T K)

theorem weighted_site_change (x : Stock d) (scale q : ℕ → ℝ) {j : Fin d} (hj : j ∈ T) :
    (∑ k, scale (w.time k) * w.weight k * (q (w.time k) * liftRow (effect (w.word k)) j)) =
    ∑ t ∈ range n, scale t * (q t * (physicalStock S x (t+1) j - physicalStock S x t j)) := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [w.physicalStock_step x _ hj, mul_sum]
  symm
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
  ring

theorem physical_transfer {V : Space d} {a : Fin d → Fin d → ℝ}
    (hu : U ⊆ T) (hv : ∀ t v, S.offers t v → v ∈ V)
    (ha : ∀ v ∈ V, ∀ j ∈ T, v j = ∑ i ∈ R, a j i * v i)
    (x : Stock d) (p : ℕ → Stock d) (p₀ : Stock d) (e : Fee d P → ℝ) (scale : ℕ → ℝ) :
    (∑ k, scale (w.time k) * w.weight k *
      (removedPrices R U T a p p₀ (w.time k) ⬝ᵥ liftRow (effect (w.word k)) + e ⬝ᵥ (w.steps k).pay)) =
    (∑ k, scale (w.time k) * w.weight k *
      physicalPairing S T p e (w.time k) (w.word k)) -
      ∑ j ∈ T \ U, ∑ t ∈ range n, scale t *
        ((p t j - p₀ j) * (physicalStock S x (t+1) j - physicalStock S x t j)) := by
  have he (k : K) :
      removedPrices R U T a p p₀ (w.time k) ⬝ᵥ liftRow (effect (w.word k)) + e ⬝ᵥ (w.steps k).pay =
      physicalPairing S T p e (w.time k) (w.word k) -
        ∑ j ∈ T \ U, (p (w.time k) j - p₀ j) * liftRow (effect (w.word k)) j := by
    have hr := ha _ (hv _ _ (w.accepts k).offer)
    unfold physicalPairing
    rw [show removedPrices R U T a p p₀ (w.time k) ⬝ᵥ liftRow (effect (w.word k)) =
      (∑ i ∈ T, p (w.time k) i * liftRow (effect (w.word k)) i) -
        ∑ j ∈ T \ U, (p (w.time k) j - p₀ j) * liftRow (effect (w.word k)) j from
          removedPrices_pairing hu hr, sub_add_eq_add_sub]
    rfl
  conv_lhs => simp only [he, mul_sub, sum_sub_distrib]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  exact
    w.weighted_site_change x scale (fun t => p t j - p₀ j) (mem_sdiff.mp hj).1

end VASS.Ordinary.Raw.Terminal.Redemption.FL.OriginalWords
