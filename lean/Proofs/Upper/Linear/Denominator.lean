import Statements.Terminal
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring

/-! Passing from a rational nonnegative direction to an integral
direction. No estimate on a denominator of the input is used. -/

namespace VASS.Linear

variable {I J : Type}

private theorem clears (t : ℚ) (h : 0 ≤ t) : ((t.num.toNat : ℕ) : ℚ) = t.den*t := by
  have e : (t.num : ℚ) = (t.den : ℚ)*t := by
    rw [mul_comm]
    exact (div_eq_iff (by exact_mod_cast t.den_pos.ne' : (t.den : ℚ) ≠ 0)).mp (Rat.num_div_den t)
  have he : (0 : ℚ) ≤ t.num := (mul_nonneg (Nat.cast_nonneg _) h).trans e.ge
  have hn : 0 ≤ t.num := by exact_mod_cast he
  rw [← e]
  exact_mod_cast Int.toNat_of_nonneg hn

theorem common_denominator (x : I → ℚ) (h : ∀ i, 0 ≤ x i) (s : Finset I) :
    ∃ n : ℕ, 0 < n ∧ ∀ i ∈ s, ∃ v : ℕ, (v : ℚ) = n*x i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by decide,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨n,hn,hv⟩ := ih
    refine ⟨n*(x i).den,Nat.mul_pos hn (x i).den_pos,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨n*(x j).num.toNat,by rw [Nat.cast_mul,clears _ (h j),Nat.cast_mul,mul_assoc]⟩
    · obtain ⟨v,he⟩ := hv j hj
      exact ⟨(x i).den*v,by rw [Nat.cast_mul,he,Nat.cast_mul];ring⟩

variable [Fintype I] {A : J → I → ℤ} {x : I → ℚ}

theorem RationalKernel.integral (hx : RationalKernel A x) (h : ∀ i, 0 ≤ x i) :
    ∃ v, Kernel A v ∧ ∀ i, 0 < v i ↔ 0 < x i := by
  obtain ⟨n,hn,he⟩ := common_denominator x h Finset.univ
  have e : ∀ i, ∃ v : ℕ, (v : ℚ) = n*x i := fun i => he i (Finset.mem_univ i)
  choose v hv using e
  refine ⟨v,fun j => ?_,fun i => ?_⟩
  · have hz : ∑ i, (A j i : ℚ) * v i = 0 := by
      calc
        _ = (n : ℚ) * ∑ i, (A j i : ℚ) * x i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [hv]
          ring
        _ = 0 := by rw [hx j,mul_zero]
    unfold read
    exact_mod_cast hz
  · have hp : (0 : ℚ) < n := by exact_mod_cast hn
    rw [← Nat.cast_pos (α := ℚ),hv,mul_pos_iff_of_pos_left hp]

end VASS.Linear
