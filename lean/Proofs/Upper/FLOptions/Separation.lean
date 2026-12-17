import Proofs.Upper.FLOptions.Request
import Proofs.Upper.FLStretches.Geometry

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

theorem separated_charge {d n N : ℕ} {W : Stretches d} {first last : Fin N → ℕ}
    {R U T : Finset (Fin d)} {z : T → ℝ} {m : Fin (n+1) → T → ℝ}
    (a : Fin d → Fin d → ℝ) (p₀ : Fin d → ℝ)
    (hr : R ⊆ U) (ht : U ⊆ T) (hm : 0 ≤ m)
    (ho : OrderedIntervals first last) (sep : PeakSeparation W first last)
    (jump : ∀ l i, i ∈ testedRows T R → 4 ≤ ∑ t ∈ requestCuts (first l) (last l), m t i)
    {j : Fin d} (hj : j ∈ R) {u v : ℕ} (huv : u+3 ≤ v) (hv : v < W.count) :
    let q := removedPrices R U T a (physicalPrice T z m) p₀
    4 ≤ q (W.peaks v) j - q (W.peaks u) j := by
  dsimp only
  rw [removedPrices_diff (hr hj)]
  obtain ⟨l, hl, hh⟩ := sep u v huv hv
  have h := ho.nonempty l
  refine physicalPrice_rises hm (ht (hr hj)) (hl.le.trans (h.trans hh)) ?_
    (jump l ⟨j, ht (hr hj)⟩ (by simp [testedRows, hj]))
  intro t ht'
  obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp ht').2
  exact ⟨hl.trans_le h₁, h₂.trans hh⟩

end VASS.Ordinary.Raw.Terminal.Redemption.FL
