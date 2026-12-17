import Statements.Reserves
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace VASS.Linear.Ordered.Schedule

variable {d n : ℕ} {D : Finset (Fin d)} {H : Submodule ℝ (Stock d)}
    {x : Stock d} {A : Schedule d n} {r : Fin n → ℝ} {C : ℝ}

theorem seed (hx : ∀ i, 0 ≤ x i) : ∃ a : ℝ, 0 < a ∧ ∀ i, 0 < x i → a ≤ x i := by
  let v (i : Fin d) := 1 / x i
  have hv (i : Fin d) : 0 ≤ v i := div_nonneg zero_le_one (hx i)
  let W := 1 + ∑ i, v i
  have hw : 0 < W := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ => hv i)
  refine ⟨1 / W,one_div_pos.mpr hw,fun i hi => (one_div_le hw hi).mpr ?_⟩
  exact (Finset.single_le_sum (f := v) (fun i _ => hv i) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem tail_nonneg (hr : ∀ k, 0 < r k) (j : Fin (n+1)) : 0 ≤ tail r j := by
  apply Finset.sum_nonneg
  intro k _
  split
  · exact (hr k).le
  · exact le_rfl

def amounts (n : ℕ) (a q : ℝ) (k : Fin n) := a * q ^ k.succ.val

theorem tail_le {a q : ℝ} (ha : 0 < a) (hq : 0 < q) (hq' : q ≤ 1) (j : Fin (n+1)) :
    tail (amounts n a q) j ≤ (n : ℝ) * (a * q ^ j.val * q) := by
  have hp : 0 < a * q ^ j.val * q := mul_pos (mul_pos ha (pow_pos hq _)) hq
  calc
    _ ≤ ∑ _k : Fin n, a * q ^ j.val * q := by
      apply Finset.sum_le_sum
      intro k _
      split
      · rename_i h
        rw [mul_assoc,← pow_succ]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le hq' (Nat.succ_le_of_lt h)) ha.le
      · exact hp.le
    _ = _ := by simp [nsmul_eq_mul]

theorem geometric {a : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (n : ℕ) :
    ∃ r : Fin n → ℝ, (∀ k, 0 < r k) ∧
      C * tail r 0 < a ∧ ∀ k, C * tail r k.succ < r k := by
  let W := 1 + C * n
  have hc := mul_nonneg hC (Nat.cast_nonneg (α := ℝ) n)
  have hw : 1 ≤ W := le_add_of_nonneg_right hc
  have hw' := zero_lt_one.trans_le hw
  let q := 1 / W
  have hq : 0 < q := one_div_pos.mpr hw'
  have hq' : q ≤ 1 := (div_le_iff₀ hw').mpr (by simpa using hw)
  have hs : C * n * q < 1 := by
    rw [show q = 1 / W from rfl,mul_one_div,div_lt_iff₀ hw',one_mul]
    exact lt_add_of_pos_left _ zero_lt_one
  have h (j : Fin (n+1)) : C * tail (amounts n a q) j < a * q ^ j.val := calc
    _ ≤ C * (n * (a * q ^ j.val * q)) :=
      mul_le_mul_of_nonneg_left (tail_le ha hq hq' j) hC
    _ = (C * n * q) * (a * q ^ j.val) := by ring
    _ < a * q ^ j.val := mul_lt_of_lt_one_left (mul_pos ha (pow_pos hq _)) hs
  exact ⟨amounts n a q,fun k => mul_pos ha (pow_pos hq _),by simpa using h 0,fun k => h k.succ⟩

end VASS.Linear.Ordered.Schedule
