import Statements.RecoveredPrices
import Proofs.Upper.SegmentPrice.Theorem
import Proofs.Upper.FLTransfer.RoofCost

/-! The allowance counts the stock cap three times, the
common scale once and the signed total of the omitted tests
once. The two estimates use the same array of movements. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Outer.RankSelection
open Travel Linear Linear.Ordered Linear.Ledger Linear.Grouping

variable {d n k m D H c b₀ : ℕ} {T R O U : Finset (Fin d)} {V : Space d}
    {x y z : Stock d} {p q u v w : List (Stock d)} {α β δ s W M F J : ℝ} {i : Fin d}
    {f : Fin n → Stock d} {ρ : ℕ → Stock d} {a b : ℕ → ℝ}

theorem Weighed.sublist (h : Weighed V O T x f ρ s H) (he : List.ofFn f = u++v++w) :
    ∀ z ∈ v, z ∈ V := by
  intro z hz
  have hm : z ∈ List.ofFn f := by rw [he]; simp [hz]
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp hm
  exact hj ▸ h.space j

theorem Weighed.segment (h : Weighed V T T x f ρ s H) (he : List.ofFn f = u++v++w)
    (hu : U ⊆ T) (hs : 0 < s) (hw : s ≤ W) (A : ℕ)
    (hr : Roof U (x+u.sum) v ((d:ℝ) * (2*A+1) * W))
    (hc : travel (T \ U) [v.sum] ≤ 2 * (d:ℝ) * A * W)
    (hh : ∀ i ∈ T \ U, ∀ p, p <+: v → W < (x+u.sum+p.sum) i) :
    travel Finset.univ v ≤ (H * (3 * (d * (2 * A + 1)) + 1 + 2 * d * A) : ℕ) * W := by
  have hW := hs.le.trans hw
  have ht := segment_price V T U x f ρ s u v w _ h hu he (by positivity) hr
    (fun i hi p hp => hw.trans_lt (hh i hi p hp))
  refine ht.trans ?_
  push_cast
  rw [mul_assoc (H:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith only [hw,hc]) (Nat.cast_nonneg H)

theorem both_estimates (hh : EconomicalSamples) : IntervalPrices := by
  obtain ⟨c,hc⟩ := sample_plan
  obtain ⟨b,hb⟩ := hh c
  refine ⟨max c b,?_⟩
  intro d P D j k G A V I O T x p s hm ho hp hpay hs K
  obtain ⟨f,ρ,hi,h⟩ := hc G A V I O T x p s hm ho hp hpay hs
  refine ⟨List.ofFn f,hi,?_,?_⟩
  · intro M F q hm' hw
    have hf : 0 ≤ F := (travel_nonneg T [q.sum]).trans (hw.displacement h.paid)
    have hk : price c D ≤ K := price.mono (le_max_left _ _) le_rfl
    exact (priced_samples _ _ _ _ _ _ _ h _ _ _ hm' hw).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk)
        (add_nonneg (add_nonneg (add_nonneg hm' hf) hs.le) (travel_nonneg _ _)))
  · rintro rfl R hr he u v w hu W hw hroof
    have hk : price b D ≤ K := price.mono (le_max_right _ _) le_rfl
    exact (hb V O x f ρ s hm.dim hm.small hs h R hr he u v w hu W hw hroof).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (hs.le.trans hw))

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
