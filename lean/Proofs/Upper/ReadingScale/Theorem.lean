import Statements.ReadingScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single geometric sequence works for every profile. The fraction also covers the zero floor. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Greedy Greedy.Marks Redemption

variable {d D M E F H K j m n : ℕ} {A α γ : ℝ} {s : ℕ → ℝ}

theorem reading_scale : ReadingScale := by
  intro d D M F H hd
  have hd' : 0 < D := hd
  have hq : 0 < loanSize D M := by unfold loanSize; positivity
  have hg : 1 ≤ riseSize D M F := Nat.succ_pos _
  have hr : 0 < riseSize D M F := hg
  have hb : 1 ≤ faceSize d D M F H := by
    unfold faceSize
    exact Nat.succ_le_of_lt (by positivity)
  refine ⟨hb,?_⟩
  intro A hA
  let b := faceSize d D M F H
  let g := riseSize D M F
  let m := loanSize D M
  let α := (1:ℝ) / m
  let s (i : ℕ) := A / b * (g:ℝ)^i
  have hb' : 0 < b := hb
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast hq
  have hg' : 1 ≤ (g:ℝ) := by exact_mod_cast hg
  have hα : 0 ≤ α := by unfold α; positivity
  have hs (j) : 0 ≤ s j := by unfold s; positivity
  have hh (j i : ℕ) (h : j ≤ i) : s j ≤ s i :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hg' h) (by positivity)
  have htop : ((4*(H:ℝ)+1)*s d) = A / D := by
    have hq' : 0 < (g:ℝ) := by linarith
    have hb'' : (b:ℝ) = D * (4*(H:ℝ)+1) * (g:ℝ)^d := by
      unfold b faceSize g
      push_cast
      rfl
    unfold s
    rw [hb'']
    field_simp
  refine ⟨α,s,hα,(div_le_self (by norm_num : (0:ℝ) ≤ 1) hm),?_,by simp [s,b],
    hs,fun _ _ h => hh _ _ h,?_,?_,?_⟩
  · unfold α m loanSize
    push_cast
    apply le_of_eq
    field_simp
  · intro j hj
    exact (hh _ _ hj).trans (htop ▸ le_mul_of_one_le_left (hs d) (by simp))
  · intro j hj
    have h := mul_le_mul_of_nonneg_left (hh _ _ hj) (Nat.cast_nonneg (α:=ℝ) H)
    linarith only [h,htop,hs d]
  intro j
  have he : s (j+1) = (m*F+1:ℝ)*s j := by
    have h : (g:ℝ) = (m:ℝ)*F+1 := by
      unfold g riseSize m
      push_cast
      rfl
    unfold s
    rw [pow_succ,h]
    ring
  unfold α
  rw [he,div_mul_eq_mul_div,one_mul]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < m)).mpr
  linarith only [hs j]

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
