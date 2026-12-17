import Statements.TreeExtension
import Proofs.Upper.RealDual.Solve

namespace VASS.Linear.Tree

open Matrix Finset

variable {d p h n o L M : ℕ} {K O : Type} {c : K → Finset O}
    {A : K → O → ℤ} {w x : K → ℝ} {q : O → ℝ} {r u : ℝ} {z : Finset O}

def transpose (A : K → O → ℤ) (i : O) (a : K) := A a i

noncomputable def castRows (A : K → O → ℤ) (a : K) (i : O) : ℝ := A a i

variable [Fintype K] [Fintype O]

theorem interchange (A : K → O → ℤ) (x : K → ℝ) (q : O → ℝ) :
    (∑ a, x a * evaluate (A a) q) = ∑ i, evaluate (transpose A i) x * q i := by
  simp only [evaluate,transpose,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => by ring

omit [Fintype O] in
theorem eval_balance (A : K → O → ℤ) (x : K → ℝ) (i : O) :
    evaluate (transpose A i) x = balance (castRows A) univ x i :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem dual (hr : 0 ≤ r) (h : ∀ x : K → ℝ, 0 ≤ x →
    (∑ a, x a * w a) ≤ r * ∑ i, |evaluate (transpose A i) x|) :
    ∃ q, (∀ a, w a ≤ evaluate (A a) q) ∧ ∀ i, |q i| ≤ r := by
  classical
  let D : Matrix (K ⊕ O) O ℝ := Matrix.of (Sum.elim (castRows A)
    (fun j i => if i = j then -1 else 0))
  let b : K ⊕ O → ℝ := Sum.elim (fun a => w a + evaluate (A a) (fun _ => r)) (fun _ => -(2*r))
  have H (y) (hy : Program.Prices D 0 y) : y ⬝ᵥ b ≤ 0 := by
    let x (a) := y (.inl a)
    have hy' (i) : evaluate (transpose A i) x ≤ y (.inr i) := by
      have e : (y ᵥ* D) i ≤ 0 := hy.2 i
      simp only [vecMul,dotProduct,D,of_apply,Fintype.sum_sum_type,Sum.elim_inl,
        Sum.elim_inr,mul_ite,mul_zero,mul_neg,mul_one,sum_ite_eq,mem_univ,if_true] at e
      rw [eval_balance]
      exact sub_nonpos.mp (by simpa [sub_eq_add_neg,balance,x] using e)
    have he : (∑ i, evaluate (transpose A i) x * r) +
        r * (∑ i, |evaluate (transpose A i) x|) ≤ ∑ i, y (.inr i)*(2*r) := by
      rw [mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro i _
      have h₀ : 0 ≤ y (.inr i) := hy.1 _
      rcases le_total 0 (evaluate (transpose A i) x) with h'|h'
      · rw [abs_of_nonneg h']
        linarith only [mul_le_mul_of_nonneg_right (hy' i) hr]
      · rw [abs_of_nonpos h']
        linarith only [mul_nonneg h₀ hr]
    rw [dotProduct,Fintype.sum_sum_type]
    change (∑ a, x a * (w a + evaluate (A a) (fun _ => r))) +
      (∑ i, y (.inr i) * -(2*r)) ≤ 0
    simp only [mul_add,sum_add_distrib,interchange,mul_neg,sum_neg_distrib]
    linarith only [h x (fun a => hy.1 (.inl a)),he]
  obtain ⟨y,hy,he⟩ := (Program.alternative D b).mpr H
  refine ⟨fun i => y i - r,fun a => ?_,fun i => ?_⟩
  · have hh : w a + evaluate (A a) (fun _ => r) ≤ evaluate (A a) y := he (.inl a)
    simp only [evaluate,mul_sub,sum_sub_distrib] at *
    linarith only [hh]
  · have hh : -(2*r) ≤ (D *ᵥ y) (.inr i) := he (.inr i)
    simp [mulVec,D,dotProduct,ite_mul] at hh
    exact abs_le.mpr ⟨by linarith [show 0 ≤ y i from hy i],by linarith⟩

end VASS.Linear.Tree
