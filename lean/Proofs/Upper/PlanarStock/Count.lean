import Proofs.Upper.PlanarStock.Dependence
import Proofs.Upper.PlanarStock.Slack

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Linear.Selection Finset

namespace StockPath

variable {d n l p r s : ℕ} {m : Fin n → Stock d} {a b c f : Fin n → ℝ}
  {J : Finset (Fin d)} {α : Stock d} {i : Fin d} {k : Fin n} {x y t : ℝ}

theorem fixed (m : Fin n → Stock d) (he : ∑ k, rescale m f k = 0) (a : Fin n → ℝ) (t : ℝ) :
    ∑ k, rescale m (a + t • f) k = ∑ k, rescale m a k := by
  simp only [rescale,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,mul_smul,sum_add_distrib,
    ← smul_sum,show ∑ k, f k • m k = 0 from he,smul_zero,add_zero]

theorem Change.fits (hc : Change m a l r f) (ha : Feasible J α m a) (hu : Unbroken J α m a l r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| ≤ ε → Feasible J α m (a + t • f) := by
  obtain ⟨e,he,h₁⟩ := slack univ a f (fun _ _ => ha.positive _) (fun _ _ => hc.inactive)
  let w := J ×ˢ (univ : Finset (Fin n))
  obtain ⟨e',he',h₂⟩ := slack w (fun ik => α ik.1 + pos m a ik.2.val ik.1)
    (fun ik => pos m f ik.2.val ik.1) (fun _ h => ha.paid _ (mem_product.mp h).1 _)
    (fun _ h => hc.tight ha.positive hu (mem_product.mp h).1)
  refine ⟨min e e',lt_min he he',?_⟩
  intro t ht
  obtain ⟨h,h'⟩ := le_min_iff.mp ht
  have hb (k : Fin n) : 0 ≤ (a + t • f) k := h₁ t h k (mem_univ _)
  refine ⟨hb,(fixed m hc.endpt a t).trans ha.endpt,?_,?_⟩
  · rw [cost_eq _ hb,fixed _ hc.cost,← cost_eq _ ha.positive]
    exact ha.cost
  intro i hi s
  change 0 ≤ α i + pos m (a+t • f) s i
  have hs : 0 ≤ α i + pos m a s i := ha.paid i hi s
  rw [pos_add,pos_smul]
  rcases le_or_gt n s with hn|hn
  · rwa [pos_full _ _ hn,pos_full _ _ hn,hc.endpt,smul_zero,add_zero,← pos_full _ _ hn]
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,← add_assoc]
  exact h₂ t h' (i,⟨s,hn⟩) (mem_product.mpr ⟨hi,mem_univ _⟩)

theorem Optimal.count (ha : Optimal J α m a) (hu : Unbroken J α m a l r) :
    (active a l r).card ≤ 2*d := by
  by_contra! h
  obtain ⟨f,hf⟩ := dependence m h
  obtain ⟨ε,he,ht⟩ := hf.fits ha.toFeasible hu
  have h₁ := ht ε (abs_of_pos he).le
  have h₂ := ht (-ε) (by rw [abs_neg,abs_of_pos he])
  have heq := ha.vertex _ _ h₁ h₂ (by intro i;simp;ring)
  obtain ⟨k,hk⟩ := hf.nonzero
  have hi := congrFun heq k
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,neg_mul] at hi
  linarith [mul_pos he hk]

end StockPath
end VASS.Ordinary.Raw.Terminal
