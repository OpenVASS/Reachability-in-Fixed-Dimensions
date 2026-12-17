import Proofs.Upper.Linear.Ratio

/-!
One step of elimination for strict homogeneous inequalities. After
deleting a column, b is the value on the other columns, a the coefficient
of the deleted column. We scale the other columns together by r and
put t in the deleted column. The choice is integral, including at a tie.
-/

namespace VASS.Linear.Gordan

variable {X : Type} {R : Finset X} {a b : X → ℤ}

theorem tight (hb : ∀ i ∈ R, a i ≤ 0 → 0 < b i)
    (h : ¬ ∀ i ∈ R, 0 < b i) :
    ∃ p ∈ R, 0 < a p ∧ b p ≤ 0 ∧
      ∀ i ∈ R, 0 < a i → b p * a i ≤ a p * b i := by
  push Not at h
  obtain ⟨j,hj,he⟩ := h
  have hj' : 0 < a j := lt_of_not_ge (fun g => he.not_gt (hb j hj g))
  let P := R.filter fun i => 0 < a i
  obtain ⟨p,hp,hm⟩ := Finset.exists_min_image P (fun i => (b i : ℚ)/a i)
    ⟨j,Finset.mem_filter.mpr ⟨hj,hj'⟩⟩
  obtain ⟨hp',hap⟩ := Finset.mem_filter.mp hp
  have hm' (i) (hi : i ∈ R) (h₁ : 0 < a i) : b p * a i ≤ a p * b i := by
    have e := hm i (Finset.mem_filter.mpr ⟨hi,h₁⟩)
    have e' := (div_le_div_iff₀ (by exact_mod_cast hap : (0 : ℚ) < a p)
      (by exact_mod_cast h₁ : (0 : ℚ) < a i)).mp e
    rw [mul_comm (a p)]
    exact_mod_cast e'
  refine ⟨p,hp',hap,?_,hm'⟩
  by_contra! he'
  exact (mul_pos he' hj').not_ge
    ((hm' j hj hj').trans (mul_nonpos_of_nonneg_of_nonpos hap.le he))

theorem interpolate (hb : ∀ i ∈ R, a i ≤ 0 → 0 < b i)
    (hg : ∀ p ∈ R, 0 < a p → ∀ n ∈ R, a n < 0 → b p * a n < a p * b n) :
    ∃ r t : ℕ, ∀ i ∈ R, 0 < (r : ℤ) * b i + (t : ℤ) * a i := by
  by_cases h : ∀ i ∈ R, 0 < b i
  · exact ⟨1,0,by simpa using h⟩
  obtain ⟨p,hp,hap,hbp,hm⟩ := tight hb h
  let K := R.sup (fun i => (a i).natAbs) + 1
  refine ⟨K*(a p).toNat,K*(-b p).toNat + 1,?_⟩
  intro i hi
  have hk : 0 < (K : ℤ) := by exact_mod_cast (show 0 < K from Nat.succ_pos _)
  have ht : (a i).natAbs < K := Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (a i).natAbs) hi)
  simp only [Int.natCast_mul,Int.natCast_add,Int.toNat_of_nonneg hap.le,
    Int.toNat_of_nonneg (neg_nonneg.mpr hbp),Int.natCast_one]
  rw [show (K : ℤ) * a p * b i + (K * -b p + 1) * a i =
      K * (a p * b i - b p * a i) + a i by ring]
  by_cases ha : 0 < a i
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg hk.le (sub_nonneg.mpr (hm i hi ha))) ha
  have hs : b p * a i < a p * b i := by
    rcases lt_or_eq_of_le (le_of_not_gt ha) with e|e
    · exact hg p hp hap i hi e
    · rw [e,mul_zero]
      exact mul_pos hap (hb i hi e.le)
  have he := mul_le_mul_of_nonneg_left
    (show (1 : ℤ) ≤ a p * b i - b p * a i by omega) hk.le
  rw [mul_one] at he
  omega

end VASS.Linear.Gordan
