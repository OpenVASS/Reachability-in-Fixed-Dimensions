import Proofs.Upper.Ordered.Rows

namespace VASS.Linear.Ordered

variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
    {L : J → I → ℤ} {O : T → I → ℤ} {μ : J → ℤ} {α : I → ℕ} {β : T → ℕ}
    {p : J → ℝ} {w x : I → ℝ} {B : ℕ} {R R' : ℝ}

theorem Probe.nonnegative (h : Probe L O p) (hc : Certificate L O μ α β) :
    0 ≤ ∑ j, (μ j : ℝ)*p j := by
  obtain ⟨u,hu,ho,he⟩ := h
  simp only [← he]
  rw [dual_identity L O μ α β hc]
  exact add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hu i))
    (Finset.sum_nonneg fun t _ => mul_nonneg (Nat.cast_nonneg _) (ho t))

theorem Positive.pos (h : Positive O x) (hc : Certificate L O μ α β)
    (he : ∀ j, evaluate (L j) x = p j) :
    0 < ∑ j, (μ j : ℝ)*p j := by
  obtain ⟨t,ht⟩ := hc.1
  simp only [← he]
  rw [dual_identity L O μ α β hc]
  apply add_pos_of_nonneg_of_pos
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (h.1 i)
  · exact Finset.sum_pos' (fun t _ => mul_nonneg (Nat.cast_nonneg _) (h.2 t).le)
      ⟨t,Finset.mem_univ _,mul_pos (by exact_mod_cast ht) (h.2 t)⟩

theorem Sample.bound (h : Sample L O w p R') (hc : Certificate L O μ α β)
    (hm : ∀ j, (μ j).natAbs ≤ B) (hb : Bounded B β)
    (hr : 0 ≤ R) (hw : Approximate L O w R) :
    |∑ j, (μ j : ℝ)*p j| ≤ priceReading (Fintype.card J) (Fintype.card T) B R R' := by
  obtain ⟨x,hx,he⟩ := h
  exact (cut_estimate L O μ α β B w x R hc hm hb hr hw hx).2 p R' he

theorem Sample.upper (h : Sample L O w p 0) (hc : Certificate L O μ α β)
    (hm : ∀ j, (μ j).natAbs ≤ B) (hb : Bounded B β)
    (hr : 0 ≤ R) (hr' : 0 ≤ R') (hw : Approximate L O w R) :
    ∑ j, (μ j : ℝ)*p j ≤ priceReading (Fintype.card J) (Fintype.card T) B R R' := by
  apply (abs_le.mp (h.bound hc hm hb hr hw)).2.trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg _))

end VASS.Linear.Ordered
