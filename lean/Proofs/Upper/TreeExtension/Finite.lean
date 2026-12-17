import Proofs.Upper.TreeExtension.Dual
import Proofs.Upper.RealPrice.Signs

namespace VASS.Linear.Tree

open Matrix Finset

variable {d p h n o L M : ℕ} {K O : Type} {c : K → Finset O}
    {A : K → O → ℤ} {w x : K → ℝ} {q : O → ℝ} {r u : ℝ} {z : Finset O}

open Ordinary.Travel.Pricing.Shorten

variable [Fintype K] [Fintype O]

theorem no_balance {m : K → ℕ} (he : ∃ i, read (transpose A i) m ≠ 0) :
    1 ≤ imbalance (transpose A) (Rays.realCount m) := by
  obtain ⟨i,hi⟩ := he
  refine le_trans ?_ (single_le_sum
    (f:=fun j => |evaluate (transpose A j) (Rays.realCount m)|)
    (fun j _ => abs_nonneg _) (mem_univ i))
  dsimp only
  rw [Rays.eval_read]
  exact_mod_cast (show 1 ≤ |read (transpose A i) m| from Int.one_le_abs hi)

theorem integral {m : K → ℕ} (hm : Bounded M m) (hn : Fintype.card K ≤ n)
    (hr : 0 ≤ r) (hw : ∀ a, w a ≤ r) (hq : ∀ a, w a ≤ evaluate (A a) q) :
    Rays.realCount m ⬝ᵥ w ≤ ((n*M:ℕ):ℝ)*r * imbalance (transpose A) (Rays.realCount m) := by
  by_cases he : ∃ i, read (transpose A i) m ≠ 0
  · have hh : ((n*M:ℕ):ℝ)*r ≤ ((n*M:ℕ):ℝ)*r * imbalance (transpose A) (Rays.realCount m) :=
      le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) hr) (no_balance he)
    refine le_trans ?_ hh
    calc
      _ ≤ ∑ _ : K, (M:ℝ)*r := sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (hw a) (Nat.cast_nonneg _) |>.trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hm a) hr)
      _ ≤ _ := by
        simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_mul,← mul_assoc]
        gcongr
  · push Not at he
    have hz (i : O) : evaluate (transpose A i) (Rays.realCount m) = 0 := by
      rw [Rays.eval_read,he,Int.cast_zero]
    calc
      _ ≤ ∑ a, Rays.realCount m a * evaluate (A a) q :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hq a) (Nat.cast_nonneg _)
      _ = _ := by rw [interchange]; simp [imbalance,hz]

theorem finite_inequality (hn : Fintype.card K ≤ n) (ho : Fintype.card O ≤ o) (ha : Fits L A)
    (hr : 0 ≤ r) (hw : ∀ a, w a ≤ r) (hq : ∀ a, w a ≤ evaluate (A a) q) (hx : 0 ≤ x) :
    x ⬝ᵥ w ≤ extendCost n o L * r * imbalance (transpose A) x := by
  obtain ⟨G,hg,he⟩ := Rays.choose_signs (transpose A) x
  have hf : Fits (L+1) (transpose A) := fun i a => Nat.le_succ_of_le (ha a i)
  have hc := natural_weak (Nat.succ_pos _) (hg.bounded hf) hx he
  suffices (∀ i, 0 ≤ evaluate (G i) x) ∧
    x ⬝ᵥ w ≤ extendCost n o L * r * imbalance (transpose A) x from this.2
  apply hc.induction (Q := fun y => (∀ i, 0 ≤ evaluate (G i) y) ∧
    y ⬝ᵥ w ≤ extendCost n o L * r * imbalance (transpose A) y)
  · simp [imbalance,evaluate_zero]
  rintro _ y t ⟨m,hm,hs,rfl⟩ ⟨hy,hy'⟩ ht
  have hi (i) : 0 ≤ evaluate (G i) (Rays.realCount m) := by
    rw [Rays.eval_read]
    exact_mod_cast hs i
  obtain ⟨hp,hg'⟩ := hg.combine hi hy ht
  refine ⟨hp,?_⟩
  erw [add_dotProduct,smul_dotProduct,smul_eq_mul,hg',mul_add,mul_left_comm _ t]
  apply add_le_add _ hy'
  apply mul_le_mul_of_nonneg_left _ ht
  exact integral (fun a => (hm a).trans (box_mono (Nat.add_le_add hn ho) ho le_rfl))
    hn hr hw hq

end VASS.Linear.Tree
