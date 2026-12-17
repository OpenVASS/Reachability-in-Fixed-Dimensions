import Proofs.Upper.DatedPrices.High

namespace VASS.Ordinary.Travel.Pricing

open Linear Linear.Timeline Finset Matrix Span Shorten
open scoped Classical

variable {d h t a n E M L p k j R : ℕ} {I J K : Type} {A : Data} {b m : ℝ}
    {T : K → Term d I J} {F W : Account I} {date : K → ℕ} {x : K → ℝ}
    {y : I → ℝ} {U V P : Finset I} {i : I} {u : K}

namespace Dated

variable [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]

theorem observed (hf : Dated F h date T x A 1) (hrd : Rounds d (Fintype.card I) (Fintype.card J) m (Common.rounds A.width) A)
    (hy : F.Capped h y) (he : Balanced F h date T x (univ \ P))
    (ho : ∀ i ∈ P, ∀ t, t+1 < h → F.rate t i = F.rate (t+1) i) :
    -(x ⬝ᵥ costs T) ≤ Common.bound m A.width *
      ((x ⬝ᵥ lengths T) / A.precision +
        (∑ i ∈ univ \ P, ∑ t ∈ range (h-1), F.seam t i) +
        (∑ i ∈ univ \ P, y i) + ∑ i ∈ P, |∑ a, x a * changeOf (T a) i|) := by
  have hr := hrd.take (Nat.le_add_right (Joint.rounds A.width) (A.width+1))
  have hc : 0 ≤ Common.bound m A.width := pow_nonneg (Joint.limits hr).pos.le _
  obtain ⟨W,hw⟩ := account_seams F h hf.time hf.order
  have hx := hf.runs hw hy
  have hp : (layout y).fixed (span h) P (fun t => (track W date T x t).price) := by
    intro i hi t ht _
    change W.rate t i = W.rate (t+1) i
    rw [hw.same]
    exact ho i hi t (mem_links.mp ht).2
  have hl := common_prices _ _ _ _ _ _ m hrd hx (nested h y) (roots h y P) hp
  rw [hf.cost,hf.measure,Layout.sum_roots hx.good (roots h y (univ \ P))] at hl
  simp_rw [hf.total_change] at hl
  exact (le_max_left _ _).trans (hl.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add le_rfl (discrepancy hw he)) le_rfl) le_rfl) hc))

end Dated

theorem dated_prices : DatedPrices := by
  intro d I J K _ _ _ _ F h date T x A m b hf hrd
  refine ⟨hf.high hrd,?_⟩
  rintro rfl P y hy he ho
  exact hf.observed hrd hy he ho

end VASS.Ordinary.Travel.Pricing
