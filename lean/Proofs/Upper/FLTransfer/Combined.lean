import Proofs.Upper.FLTransfer.Affine
import Proofs.Upper.FLTransfer.Aggregate
import Proofs.Upper.FLTransfer.Total

/-! FL §3.1. The error after redistributing the constant prices depends
on the number of intervals and coordinates, independently of the word length. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Finset

theorem redistribution_error {d n N : ℕ} {R D T : Finset (Fin d)}
    {a : Fin d → Fin d → ℝ} {S p : ℕ → Fin d → ℝ} {p₀ : Fin d → ℝ}
    {W : ℕ → ℝ} {A δ : ℝ} {J : Finset ℕ} {l r : ℕ → ℕ} {w : ℕ → ℝ}
    (ht : D ⊆ T) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (ha : ∀ j ∈ T, ∀ i ∈ R, |a j i| ≤ A)
    (hS : ∀ t, ∀ i ∈ R, 0 ≤ S t i)
    (hmove : ∀ j ∈ T, ∀ t, S t j - S 0 j = ∑ i ∈ R, a j i * (S t i - S 0 i))
    (hJ : J.card ≤ N)
    (hdecomp : ∀ f : ℕ → ℝ, ∑ t ∈ range n, W t * f t =
      ∑ i ∈ J, w i * ∑ t ∈ Ico (l i) (r i), f t)
    (hlr : ∀ i ∈ J, l i ≤ r i) (hw : ∀ i ∈ J, 0 ≤ w i)
    (hp : Monotone p)
    (hband : ∀ i ∈ J, ∀ j ∈ T \ D, ∀ t ∈ Ico (l i) (r i),
      0 ≤ p t j - p₀ j ∧ p t j - p₀ j ≤ δ)
    (hscale : ∀ i ∈ J, ∀ t ∈ Icc (l i) (r i), w i * ∑ k ∈ R, S t k ≤ 1) :
    |(∑ t ∈ range n, W t * ∑ j ∈ T, p t j * (S (t+1) j - S t j)) -
      (∑ t ∈ range n, W t * ∑ j, removedPrices R D T a p p₀ t j *
        (S (t+1) j - S t j))| ≤ (d : ℝ) * N * (4 * A * δ) := by
  have recov (t : ℕ) (_ : t ∈ range n) (j : Fin d) (hj : j ∈ T) :
      S (t+1) j - S t j = ∑ i ∈ R, a j i * (S (t+1) i - S t i) := by
    rw [← sub_sub_sub_cancel_right (S (t+1) j) (S t j) (S 0 j),
      hmove j hj, hmove j hj, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have bound := aggregate_bound n N (T \ D) S p p₀ W A δ J l r w hA hδ hJ
    hdecomp hlr hw (fun _ _ j _ _ _ h => hp h j) hband (by
      intro i hi j hj t htime
      exact affine_oscillation hA ha hS hmove (mem_sdiff.mp hj).1 (hw i hi)
        (hscale i hi t htime) (hscale i hi _ (mem_Icc.mpr ⟨le_rfl, hlr i hi⟩)))
  rw [removedPrices_total S W n ht recov, sub_sub_cancel]
  exact bound

end VASS.Ordinary.Raw.Terminal.Redemption.FL
