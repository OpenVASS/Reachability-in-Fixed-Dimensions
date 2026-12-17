import Proofs.Upper.FLDual.Rows

/-! A floor multiplier contributes to each row in its measured set, at
the cut of that floor. The reverse exit rows give a constant price. -/
namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Matrix VASS.Linear.Timeline

variable {n : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {P : Job n I J} {v : K → VASS.Linear.Timeline.Step n I J} {x : K → ℝ}
    {R : Finset I} {S : Finset (Fin (n+1))} {b : ℝ}

noncomputable def floorIncrement (R : Finset I) (weight : S → ℝ) (h : Fin (n+1)) (i : I) : ℝ := by
  classical
  exact if i ∈ R then ∑ c : S, if c.val = h then weight c else 0 else 0

omit [Fintype I] [Fintype J] [Fintype K] in
theorem floorIncrement_nonneg {weight : S → ℝ} (hl : 0 ≤ weight) : 0 ≤ floorIncrement R weight := by
  classical
  intro h i
  unfold floorIncrement
  split
  · exact Finset.sum_nonneg fun c _ => by split <;> first | exact hl c | exact le_rfl
  exact le_rfl

omit [Fintype J] [Fintype K] in
theorem floorIncrement_pairing (R : Finset I) (weight : S → ℝ) (f : Fin (n+1) → I → ℝ) :
    (∑ h, floorIncrement R weight h ⬝ᵥ f h) = ∑ c : S, weight c * ∑ i ∈ R, f c i := by
  classical
  calc
    _ = ∑ h : Fin (n+1), ∑ i ∈ R, ∑ c : S, (if c.val = h then weight c else 0) * f h i := by
      apply Finset.sum_congr rfl
      intro h _
      simp only [dotProduct,floorIncrement]
      have hfilter : Finset.univ.filter (fun i => i ∈ R) = R := by simp
      conv_rhs => rw [← hfilter,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ R <;> simp only [hi,if_true,if_false,zero_mul,Finset.sum_mul]
    _ = ∑ h : Fin (n+1), ∑ c : S, ∑ i ∈ R, (if c.val = h then weight c else 0) * f h i := by
      apply Finset.sum_congr rfl
      intro h _
      rw [Finset.sum_comm]
    _ = ∑ c : S, ∑ i ∈ R, ∑ h : Fin (n+1), (if c.val = h then weight c else 0) * f h i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = _ := by simp [ite_mul,Finset.mul_sum]

omit [Fintype I] [Fintype J] [Fintype K] in
theorem floorIncrement_total (weight : S → ℝ) {i : I} (hi : i ∈ R) :
    ∑ h ∈ S, floorIncrement R weight h i = ∑ c : S, weight c := by
  classical
  simp only [floorIncrement,if_pos hi,Finset.sum_comm (s := S)]
  exact Finset.sum_congr rfl fun c _ => by simp [c.property]

def floorWeight (y : FloorRow n I J S → ℝ) (c : S) := y (.inr c)
def endWeight (y : FloorRow n I J S → ℝ) (i : I) := y (.inl (.inr i))
def baseWeight (y : FloorRow n I J S → ℝ) (r : Constraint n I J) := y (.inl (.inl r))

noncomputable def combinedWeight (R : Finset I) (y : FloorRow n I J S → ℝ) : Constraint n I J → ℝ :=
  baseWeight y + Sum.elim (fun hi => floorIncrement R (floorWeight y) hi.1 hi.2) 0

omit [Fintype I] [Fintype J] [Fintype K] in
theorem combined_nonneg (R : Finset I) {y : FloorRow n I J S → ℝ} (hy : 0 ≤ y) :
    0 ≤ combinedWeight R y := by
  rintro (⟨h,i⟩|j)
  · exact add_nonneg (hy _) (floorIncrement_nonneg (R := R) (fun c => hy (.inr c)) h i)
  exact add_nonneg (hy _) le_rfl

omit [Fintype I] [Fintype J] [Fintype K] in
theorem combined_cuts (R : Finset I) {y : FloorRow n I J S → ℝ} (hy : 0 ≤ y)
    {i : I} (hi : i ∈ R) : ∑ c : S, floorWeight y c ≤ ∑ h ∈ S, cutPart (combinedWeight R y) h i := by
  rw [← floorIncrement_total (floorWeight y) hi]
  apply Finset.sum_le_sum
  intro h _
  exact le_add_of_nonneg_left (hy (.inl (.inl (.inl (h,i)))))

omit [Fintype K] in
theorem combined_pairing (R : Finset I) (y : FloorRow n I J S → ℝ) (f : Constraint n I J → ℝ) :
    combinedWeight R y ⬝ᵥ f = baseWeight y ⬝ᵥ f +
      ∑ h : S, floorWeight y h * ∑ i ∈ R, f (.inl (h.val,i)) := by
  have hf := floorIncrement_pairing R (floorWeight y) (fun h i => f (.inl (h,i)))
  rw [combinedWeight,add_dotProduct,← hf]
  congr 1
  simp only [dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,Sum.elim_inl,
    Sum.elim_inr,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]

omit [Fintype K] in
theorem column_pairing (R : Finset I) (y : FloorRow n I J S → ℝ) (k : K) :
    - (y ᵥ* floorColumns v R S) k =
      pairing (endWeight y) (cutPart (combinedWeight R y)) (feePart (combinedWeight R y)) (v k) := by
  have he : (y ᵥ* floorColumns v R S) k =
      (combinedWeight R y ᵥ* entries v) k - endWeight y ⬝ᵥ (v k).change := by
    change (∑ c, y c * floorColumns v R S c k) =
      combinedWeight R y ⬝ᵥ (fun c => entries v c k) - endWeight y ⬝ᵥ (v k).change
    rw [combined_pairing]
    simp only [dotProduct,Fintype.sum_sum_type,floorColumns,Matrix.of_apply,Sum.elim_inl,
      Sum.elim_inr,baseWeight,endWeight,floorWeight,mul_neg,Finset.sum_neg_distrib]
    ring
  rw [he,price_at,pairing,stockPrice,sub_dotProduct,profit]
  ring

end VASS.Ordinary.Raw.Terminal.Redemption.FL
