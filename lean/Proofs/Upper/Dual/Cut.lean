import Proofs.Upper.Dual.Bound

/-! The lower bound on the erased part supplies the upper bound on
the part kept. This avoids estimates on the old readings themselves. -/

namespace VASS.Linear

theorem cut_estimate : CutEstimate := by
  intro I J T _ _ _ L O μ α β B w x R hc hm hb hr hw hx r t
  have he := hc.low hb hr (fun i => (hx.1 i).1) (hx.lower hr hw.2.2)
  have hf := hc.low hb hr (fun i => (hx.complement.1 i).1) (hx.complement.lower hr hw.2.2)
  simp only [evaluate_sub,mul_sub,Finset.sum_sub_distrib] at hf
  have h := abs_le.mp (abs_price_sum hm hw.2.1)
  have hn : 0 ≤ ((Fintype.card J*B : ℕ) : ℝ)*R := mul_nonneg (Nat.cast_nonneg _) hr
  have ha : |∑ j, (μ j : ℝ)*evaluate (L j) x| ≤ cutSize r t B R := by
    unfold cutSize r t
    rw [Nat.add_mul,Nat.cast_add,add_mul]
    exact abs_le.mpr ⟨by linarith only [he,hn],by linarith only [hf,h.2]⟩
  refine ⟨ha,fun p R' hp => ?_⟩
  have ht := abs_price_sum hm hp
  simp only [mul_sub,Finset.sum_sub_distrib] at ht
  have h₁ := abs_le.mp ha
  have h₂ := abs_le.mp ht
  unfold r at *
  exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.2],by linarith only [h₁.2,h₂.1]⟩

end VASS.Linear
