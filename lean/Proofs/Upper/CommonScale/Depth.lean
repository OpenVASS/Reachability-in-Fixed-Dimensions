import Statements.CommonScale
import Proofs.Upper.Gap.Estimates

namespace VASS.Ordinary.Raw.Terminal

open Chain Travel
variable {P R W K S Q T B A D L V U M E t r i j : ℕ}

def depth (R W : ℕ) := R / spacing W

theorem depth_le (R W : ℕ) : depth R W * spacing W ≤ R := Nat.div_mul_le_self ..

theorem large (hr : spacing W*P ≤ R) : P ≤ depth R W := by
  rw [mul_comm] at hr
  exact (Nat.le_div_iff_mul_le (show 0 < spacing W by unfold spacing;omega)).mpr hr

theorem residue (R W : ℕ) : 1024 * depth R W ≤ R := by
  have h := depth_le R W
  unfold spacing at h
  rw [Nat.mul_left_comm, Nat.mul_succ,mul_add] at h
  omega

theorem enough (hp : 0 < P) (hr : spacing W*P ≤ R) :
    2 ≤ unit R W ∧ 2^P ≤ unit R W ∧ 2^R*unit R W^128 ≤ quota R W ∧
      quota R W*unit R W^40 = 2^(R+R/4) := by
  have he := large hr
  have hh := residue R W
  unfold depth at he hh
  unfold unit quota
  refine ⟨Gap.exp_mono (show 1 ≤ R/spacing W by omega),Gap.exp_mono he,?_,?_⟩
  · rw [← pow_mul,← pow_add]
    exact Gap.exp_mono (by omega)
  · rw [← pow_mul,← pow_add]
    congr 1
    omega

theorem low (R W : ℕ) : unit R W ^ (150*(W+1)) ≤ 2^R := by
  rw [unit,← pow_mul]
  exact Gap.exp_mono ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right (W+1)
    (show 150 ≤ 1024 by decide))).trans (depth_le R W))

theorem radix (hp : 0 < P) (hw : W ≤ P) (hr : spacing W*P ≤ R) :
    portLimit R ≤ 2^allowance (unit R W) := by
  have hh := large hr
  have h₁ : depth R W + 1 ≤ 2^depth R W := Nat.lt_two_pow_self
  have h₂ : W+1 ≤ 2^depth R W := by omega
  have h₃ : R < (depth R W+1)*spacing W := by
    exact (Nat.div_lt_iff_lt_mul (show 0 < spacing W by unfold spacing;omega)).mp
      (Nat.lt_succ_self _)
  have h₄ : R ≤ 2^(depth R W + (10+depth R W)) := by
    rw [pow_add,pow_add]
    exact h₃.le.trans (Nat.mul_le_mul h₁ (Nat.mul_le_mul_left 1024 h₂))
  have h₅ : R+R/2 ≤ 2^(depth R W * 150) := by
    refine le_trans (b := 2^(depth R W+(10+depth R W)+1)) ?_ (Gap.exp_mono (by omega))
    rw [pow_succ]
    omega
  unfold portLimit allowance unit
  rw [← pow_mul]
  exact Gap.exp_mono h₅

end VASS.Ordinary.Raw.Terminal
