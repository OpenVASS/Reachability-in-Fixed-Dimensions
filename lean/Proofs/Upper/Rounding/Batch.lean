import Statements.Rounding
import Proofs.Upper.Linear.Read

/-! A batch is a difference of cumulative floors. The excess in one
batch is at most a single copy per constituent. -/

namespace VASS.Ordinary.Rounding

variable {d p : ℕ} {I : Type} [Fintype I] (C : I → List (Arc d)) (n : I → ℕ)

@[simp] theorem amount_zero (p n : ℕ) : amount p n 0 = 0 := by simp [amount]
theorem amount_last (hp : 0 < p) (n : ℕ) : amount p n p = n := Nat.mul_div_cancel_left n hp

theorem progress (p n k : ℕ) :
    amount p n k + batch p n k = amount p n (k+1) := by
  exact Nat.add_sub_of_le (Nat.div_le_div_right (Nat.mul_le_mul_right n (Nat.le_succ k)))

theorem amount_bound (hp : 0 < p) (n k : ℕ) :
    p*amount p n k ≤ k*n ∧ k*n < p*amount p n k + p := by
  have h := Nat.lt_mul_div_succ (k*n) hp
  rw [Nat.mul_succ] at h
  exact ⟨Nat.mul_div_le _ _,h⟩

theorem batch_le (hp : 0 < p) (n k : ℕ) : p*batch p n k ≤ n+p := by
  have h := (amount_bound hp n (k+1)).1
  rw [← progress p n k,Nat.mul_add p,Nat.succ_mul k] at h
  have he := (amount_bound hp n k).2
  omega

theorem batch_bound : BatchBound := by
  intro d I _ p k C n hp
  rw [← Nat.add_mul_div_left _ _ hp]
  apply (Nat.le_div_iff_mul_le hp).mpr
  rw [Nat.mul_comm _ p,total,total,single,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← Nat.mul_assoc,← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (batch_le hp _ _)

theorem total_step (p k : ℕ) :
    total C (fun i => amount p (n i) k) + total C (fun i => batch p (n i) k) =
      total C (fun i => amount p (n i) (k+1)) := by
  simp only [total,← Finset.sum_add_distrib,← Nat.add_mul,progress]

theorem volume_step (p k : ℕ) (j : Fin d) :
    volume C (fun i => amount p (n i) k) j + volume C (fun i => batch p (n i) k) j =
      volume C (fun i => amount p (n i) (k+1)) j := by
  simp only [volume,← Finset.sum_add_distrib,← add_mul,← Nat.cast_add,progress]

theorem weighted_bound {X : Type} (f : X → ℤ) (b : X → ℕ)
    (h : ∀ i, (f i).natAbs ≤ b i) (S : Finset X) :
    (∑ i ∈ S, f i).natAbs ≤ ∑ i ∈ S, b i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hne ih =>
    rw [Finset.sum_insert hne,Finset.sum_insert hne]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (h i) ih)

theorem proportional (hp : 0 < p) (n k : ℕ) :
    ((p : ℤ)*amount p n k - (k : ℤ)*n).natAbs ≤ p := by
  rw [← Nat.cast_mul,← Nat.cast_mul]
  obtain ⟨a,b⟩ := amount_bound hp n k
  omega

theorem interpolation : Interpolation := by
  intro d I _ p k V C n j hp he
  simp only [volume,single,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply weighted_bound
  intro i
  rw [← mul_assoc,← mul_assoc,← sub_mul,Int.natAbs_mul]
  exact Nat.mul_le_mul (proportional hp _ _) (he i)

end VASS.Ordinary.Rounding
