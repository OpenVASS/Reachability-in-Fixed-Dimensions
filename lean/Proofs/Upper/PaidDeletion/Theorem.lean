import Proofs.Upper.PaidDeletion.Individual

namespace VASS.Ordinary.Travel.Pricing.Shorten

open Matrix

variable {d k l L B C D H M R E s : ℕ} {I J K O P : Type}
  {t : K → Term d I J} {Q : K → Query d J}
  {A : K → O → Arc d → ℤ} {U : K → P → Arc d → ℤ}
  {e y z : K → Holding d} {f g w : K → List (Arc d)} {b θ : ℝ}

theorem paid_deletion : PaidDeletion := by
  intro d I J K O P iI iK iO iP t A U B C D L θ e y f hθ hl h hs hd
  have hf := fits_diff hs hd.revise
  have hi := hd.bound.trans hl
  rcases h.choice hθ hf hi hd.zero with he | ⟨a,ha⟩
  · refine ⟨y,f,hd.revise,hd.positive,hd.bound,?_⟩
    rw [h.cancel f hf hi hd.zero,he,hd.zero]
    simp
  · have hp : 0 < pairing t f a := (mul_nonneg hθ (Nat.cast_nonneg _)).trans_lt ha
    obtain ⟨z,g,hr,hg,hn,hp'⟩ := individual hs hd.revise a hp
    refine ⟨z,g,hr,hg,hn.trans hd.bound,?_⟩
    rw [hp']
    exact (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (h.cost (fits_diff hs hr) (hn.trans hi))) hθ).trans ha.le

end VASS.Ordinary.Travel.Pricing.Shorten
