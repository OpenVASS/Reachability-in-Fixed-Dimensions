import Proofs.Upper.Linear.Ratio

/-! Signed kernel relations give nonnegative ones with exactly the
same bound. A least ratio either produces the desired sign pattern
or deletes a coordinate from the active support. -/

namespace VASS.Linear

variable {I J : Type} [Fintype I] {A : J → I → ℤ} {δ : ℕ} {x : I → ℕ}

theorem RelationBound.oriented (h : RelationBound A δ)
    (hx : Kernel A x) (hn : ∃ i, 0 < x i) :
    ∃ z : I → ℤ, (∀ j, ∑ i, A j i * z i = 0) ∧ (∀ i, x i = 0 → z i = 0) ∧
      (∀ i, (z i).natAbs ≤ δ) ∧ ∃ i, 0 < z i := by
  obtain ⟨z,hz,h₀,hb,i,hi⟩ := h x hx hn
  rcases lt_or_gt_of_ne hi with hp | hp
  · refine ⟨fun j => -z j,fun j => ?_,fun j hj => ?_,fun j => ?_,i,neg_pos.mpr hp⟩
    · simp only [mul_neg,Finset.sum_neg_distrib,hz,neg_zero]
    · simp [h₀ j hj]
    · rw [Int.natAbs_neg];exact hb _
  · exact ⟨z,hz,h₀,hb,i,hp⟩

theorem kernel_difference {z : I → ℤ} {y : I → ℕ} {p q : ℤ}
    (hx : Kernel A x) (hz : ∀ j, ∑ i, A j i * z i = 0)
    (hy : ∀ i, (y i : ℤ) = p*x i - q*z i) : Kernel A y := by
  intro j
  calc
    read (A j) y = ∑ i, (p*(A j i * x i) - q*(A j i * z i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hy]
      ring
    _ = p*read (A j) x - q*(∑ i, A j i * z i) := by
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]
      rfl
    _ = 0 := by rw [hx j,hz j,mul_zero,mul_zero,sub_zero]

private theorem orient (h : RelationBound A δ) (x : I → ℕ)
    (hx : Kernel A x) (hn : ∃ i, 0 < x i) :
    ∃ v, Kernel A v ∧ (∀ i, x i = 0 → v i = 0) ∧ Bounded δ v ∧ ∃ i, 0 < v i := by
  obtain ⟨z,hz,h₀,hb,hp⟩ := h.oriented hx hn
  obtain ⟨i,hi,he⟩ := least_ratio x hp
  have hxi : 0 < x i := Nat.pos_of_ne_zero fun e => hi.ne' (h₀ i e)
  let y := fun j => (z i*x j - (x i : ℤ)*z j).toNat
  have hy : ∀ j, (y j : ℤ) = z i*x j - (x i : ℤ)*z j :=
    fun j => Int.toNat_of_nonneg (sub_nonneg.mpr (he j))
  have hs : ∀ j, x j = 0 → y j = 0 := fun j hj => by simp [y,hj,h₀ j hj]
  by_cases hne : ∃ j, 0 < y j
  · have hyi : y i = 0 := by simp [y,mul_comm (z i)]
    have hd := support_drop hs hxi hyi
    obtain ⟨v,hv,h₁,h₂,h₃⟩ := orient h y (kernel_difference hx hz hy) hne
    exact ⟨v,hv,fun j hj => h₁ j (hs j hj),h₂,h₃⟩
  · have hpos : ∀ j, 0 ≤ z j := by
      intro j
      have heq := hy j
      rw [Nat.eq_zero_of_not_pos (fun hj => hne ⟨j,hj⟩),Int.natCast_zero] at heq
      have he' := sub_eq_zero.mp heq.symm
      apply Int.le_of_mul_le_mul_left _ (by omega : 0 < (x i : ℤ))
      rw [mul_zero,← he']
      exact mul_nonneg hi.le (Int.natCast_nonneg _)
    refine ⟨fun j => (z j).toNat,fun j => ?_,fun j hj => ?_,fun j => ?_,i,?_⟩
    · simp only [read,Int.toNat_of_nonneg (hpos _),hz]
    · simp [h₀ j hj]
    · have := hb j;dsimp only;omega
    · dsimp only;omega
termination_by (support x).card

theorem RelationBound.rays (h : RelationBound A δ) : RayBound A δ := orient h

end VASS.Linear
