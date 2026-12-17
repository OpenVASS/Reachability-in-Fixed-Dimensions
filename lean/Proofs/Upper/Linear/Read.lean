import Statements.Linear
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Basic estimates for integer readings of natural markings. -/

namespace VASS.Linear

variable {I J : Type} [Fintype I] {A : J → I → ℤ} {a : I → ℤ}
    {x y : I → ℕ} {M N : ℕ}

theorem read_add (a : I → ℤ) (x y : I → ℕ) :
    read a (fun i => x i + y i) = read a x + read a y := by
  simp [read,mul_add,Finset.sum_add_distrib]

theorem read_zero (a : I → ℤ) : read a (fun _ => 0) = 0 := by simp [read]

theorem read_smul (a : I → ℤ) (x : I → ℕ) (n : ℕ) :
    read a (fun i => n * x i) = (n : ℤ) * read a x := by
  unfold read
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Int.natCast_mul]
  ring

theorem read_sub (a : I → ℤ) (h : ∀ i, y i ≤ x i) :
    read a (fun i => x i - y i) = read a x - read a y := by
  unfold read
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Int.natCast_sub (h i),mul_sub]

theorem Kernel.add (h : Kernel A x) (g : Kernel A y) : Kernel A (fun i => x i + y i) :=
  fun j => by rw [read_add,h j,g j,add_zero]

theorem Kernel.zero (A : J → I → ℤ) : Kernel A (fun _ => 0) := fun _ => read_zero _

omit [Fintype I] in
theorem sum_abs_le (f : I → ℤ) (s : Finset I) (h : ∀ i, (f i).natAbs ≤ M) :
    (∑ i ∈ s, f i).natAbs ≤ s.card * M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.succ_mul,Nat.add_comm _ M]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (h i) ih)

theorem read_bound (ha : ∀ i, (a i).natAbs ≤ M) (hx : Bounded N x) :
    (read a x).natAbs ≤ Fintype.card I * (M*N) := by
  apply sum_abs_le
  intro i
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.mul_le_mul (ha i) (hx i)

omit [Fintype I] in
theorem Bounded.mono (h : Bounded M x) (he : M ≤ N) : Bounded N x :=
  fun i => (h i).trans he

omit [Fintype I] in
theorem Bounded.add (h : Bounded M x) (g : Bounded N y) :
    Bounded (M+N) (fun i => x i + y i) := fun i => Nat.add_le_add (h i) (g i)

end VASS.Linear
