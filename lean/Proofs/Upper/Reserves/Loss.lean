import Proofs.Upper.Reserves.Geometric

namespace VASS.Linear.Ordered.Schedule

variable {d n : ℕ} {D : Finset (Fin d)} {H : Submodule ℝ (Stock d)}
    {x : Stock d} {A : Schedule d n} {r : Fin n → ℝ} {C : ℝ}

theorem loss_bound (A : Schedule d n) :
    ∃ C : ℝ, 0 ≤ C ∧ (A.deduction : ℝ) ≤ C ∧
      ∀ k i, -(A.direction k i : ℝ) ≤ C := by
  let loss (k : Fin n) (i : Fin d) := |(A.direction k i : ℝ)|
  have h (k : Fin n) : 0 ≤ ∑ i, loss k i := Finset.sum_nonneg fun i _ => abs_nonneg _
  let W := ∑ k, ∑ i, loss k i
  have hw : 0 ≤ W := Finset.sum_nonneg fun k _ => h k
  have ha : (A.deduction : ℝ) ≤ A.deduction + W := le_add_of_nonneg_right hw
  refine ⟨_,(Nat.cast_nonneg _).trans ha,ha,fun k i => ?_⟩
  apply le_add_of_nonneg_of_le (Nat.cast_nonneg _)
  exact (neg_le_abs _).trans
    ((Finset.single_le_sum (f := loss k) (fun i _ => abs_nonneg _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun k => ∑ i, loss k i) (fun k _ => h k) (Finset.mem_univ k)))

theorem Guarded.reserve (h : A.Guarded D H x) (hc : 0 ≤ C) :
    ∃ r : Fin n → ℝ, (∀ k, 0 < r k) ∧
      ∀ i ∈ D, C * tail r (A.activation i) < A.initial x r i := by
  obtain ⟨a,ha,hi⟩ := seed h.nonneg
  obtain ⟨r,hr,h₀,hs⟩ := geometric ha hc n
  refine ⟨r,hr,fun i hD => ?_⟩
  unfold initial
  cases he : A.activation i using Fin.cases with
  | zero => simpa using h₀.trans_le (hi i (h.marked i hD he))
  | succ k => simpa using hs k

def credit (A : Schedule d n) (C : ℝ) (r : Fin n → ℝ) (i : Fin d) (k : Fin n) :=
  r k * (A.direction k i : ℝ) + C * (if A.activation i < k.succ then r k else 0)

theorem Guarded.credit_nonneg (h : A.Guarded D H x)
    (hc : ∀ k i, -(A.direction k i : ℝ) ≤ C) (hr : ∀ k, 0 < r k) (i : Fin d) (hi : i ∈ D)
    (k : Fin n) : 0 ≤ A.credit C r i k := by
  unfold credit
  split
  · have ht := mul_le_mul_of_nonneg_right (hc k i) (hr k).le
    rw [neg_mul,mul_comm (A.direction k i : ℝ)] at ht
    exact neg_le_iff_add_nonneg'.mp ht
  · rename_i hn
    rw [mul_zero,add_zero]
    have h₁ : 0 ≤ A.direction k i := by
      rcases lt_or_eq_of_le (le_of_not_gt hn) with he | he
      · exact h.earlier i hi k he
      · exact zero_le_one.trans (h.hit i hi k he)
    exact mul_nonneg (hr k).le (by exact_mod_cast h₁)

theorem credit_sum (A : Schedule d n) (C : ℝ) (r : Fin n → ℝ) (i : Fin d) :
    (∑ k, A.credit C r i k) = A.movement r i + C * tail r (A.activation i) := by
  simp [credit,movement,tail,Finset.sum_apply,Finset.sum_add_distrib,Finset.mul_sum,liftRow]

end VASS.Linear.Ordered.Schedule
