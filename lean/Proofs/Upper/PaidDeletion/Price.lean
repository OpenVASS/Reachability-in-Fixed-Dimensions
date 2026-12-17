import Proofs.Upper.PaidDeletion.Norm

namespace VASS.Ordinary.Travel.Pricing.Shorten

open Matrix

variable {d k l L B C D H M R E s : ℕ} {I J K O P : Type}
  {t : K → Term d I J} {Q : K → Query d J}
  {A : K → O → Arc d → ℤ} {U : K → P → Arc d → ℤ}
  {e y z : K → Holding d} {f g w : K → List (Arc d)} {b θ : ℝ}

variable [Fintype K]

theorem zero_sum_lower {v : K → ℝ} {r : ℝ} (h : (∑ a, v a) = 0)
    (hu : ∀ a, v a ≤ r) (a : K) :
    r - v a ≤ Fintype.card K * r := by
  have he := Finset.single_le_sum (f:=fun i => r - v i)
    (fun i _ => sub_nonneg.mpr (hu i)) (Finset.mem_univ a)
  simpa only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    h,sub_zero] using he

theorem zero_sum_prices {v : K → ℝ} (h : (∑ a, v a) = 0)
    (hc : Fintype.card K ≤ C) (hθ : 0 ≤ θ)
    (hu : ∀ a, v a ≤ θ * fee C) (a : K) : |v a| ≤ threshold C * θ := by
  have hp : 0 ≤ θ * fee C := by positivity
  have he := (zero_sum_lower h hu a).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hp)
  unfold threshold
  push_cast
  have hn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) C) hp
  exact abs_le.mpr ⟨by linarith,by linarith [hu a]⟩

variable [Fintype I] [Fintype O] [Fintype P]

theorem Static.cost (h : Static t A U B C θ)
    (hf : fits (queries t) f) (hl : lengthSum f ≤ B) :
    targetWeight C * normI (observe A f) + localSize U f ≤ fee C := by
  rw [fee,Nat.succ_mul]
  have hi := Nat.mul_le_mul_left C (hl.trans h.bound)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ ((h.common.observe_le hf).trans hi))
    ((h.localRows.localSize_le hf).trans hi)

theorem Static.choice (h : Static t A U B C θ) (hθ : 0 ≤ θ)
    (hf : fits (queries t) f) (hl : lengthSum f ≤ B) (ho : observe A f = 0) :
    localSize U f = 0 ∨ ∃ a, θ * fee C < pairing t f a := by
  by_cases he : ∀ a, pairing t f a ≤ θ * fee C
  · exact Or.inl (h.refine f hf hl ho (zero_sum_prices (h.cancel f hf hl ho) h.count hθ he))
  push Not at he
  exact Or.inr he

end VASS.Ordinary.Travel.Pricing.Shorten
