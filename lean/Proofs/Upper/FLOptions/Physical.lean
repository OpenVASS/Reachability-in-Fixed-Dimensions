import Proofs.Upper.FLOptions.Total
import Proofs.Upper.FLPhysical.Transfer

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL.OriginalWords

open Matrix Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Finset

variable {d n P D N : ℕ} {T R U : Finset (Fin d)} {S : Positions d n P}
    {x : Stock d} {z : T → ℝ} {m : Fin (n+1) → T → ℝ}
    {e : Fee d P → ℝ} {K : Type} [Fintype K] (w : OriginalWords S D T K)

theorem scaled_physical {V : Space d} {a : Fin d → Stock d} {s δ A : ℝ}
    (hu : U ⊆ T) (hv : ∀ t v, S.offers t v → v ∈ V)
    (ha : ∀ v ∈ V, ∀ j ∈ T, v j = ∑ i ∈ R, a j i * v i)
    (hp : VASS.Linear.Ledger.Paid T x (List.ofFn S.old))
    (h : Prices (S.job T x (x+(List.ofFn S.old).sum)) w.steps w.weight z m e (δ*s))
    (p₀ : Stock d) (scale : ℕ → ℝ) (hs : 0 < s) (hA : 0 ≤ A)
    (hw : ∀ t, scale t ≤ 1/s) (hδ : δ ≤ 1) (hn : N*δ ≤ 1)
    (herr : |∑ j ∈ T \ U, ∑ t ∈ range n, scale t *
        ((physicalPrice T z m t j - p₀ j) * (physicalStock S x (t+1) j - physicalStock S x t j))| ≤
        (d : ℝ)*N*(4*A*δ)) :
    (∑ k, scale (w.time k) * w.weight k *
      (removedPrices R U T a (physicalPrice T z m) p₀ (w.time k) ⬝ᵥ liftRow (effect (w.word k)) +
        e ⬝ᵥ (w.steps k).pay)) ≤ 1 + 4*d*A := by
  rw [w.physical_transfer hu hv ha x]
  obtain ⟨hc, hb⟩ := w.physical_pairing_charge hp h
  simp only [mul_assoc (scale _)]
  exact scaled_total (fun k => scale (w.time k)) _ hs hA (fun k => hw _)
    (fun k => mul_nonneg (w.nonneg k) (hc k)) hb herr hδ hn

end VASS.Ordinary.Raw.Terminal.Redemption.FL.OriginalWords
