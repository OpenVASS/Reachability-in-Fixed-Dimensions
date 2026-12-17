import Statements.EditGrid
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common finite chain for all price coordinates. -/

namespace VASS.Linear.Edit

open Finset Matrix
open scoped Classical

variable {I J U : Type} {i : I} {j : J} {u : U} {h t r n l w K D a b : ℕ}
    {T : ℕ → Finset I} {x y : ℝ} {s g z : Finset ℕ} {m : U → ℝ}
    {v : U → Item I J} {e : Item I J} {p q : Rates I J}

abbrev Grid (K D : ℕ) := Fin (scale K D + 1)

noncomputable def code (K D : ℕ) (x : ℝ) : Grid K D :=
  ⟨min ⌊(x+2*K)*(16*D)⌋₊ (scale K D),Nat.lt_succ_of_le (min_le_right ..)⟩

noncomputable def decode (n : Grid K D) : ℝ := n.val / (16*(D : ℝ)) - 2*K

theorem code_mono (K D : ℕ) : Monotone (code K D) := by
  intro x y h
  exact Fin.mk_le_mk.mpr (min_le_min_right _
    (Nat.floor_mono (mul_le_mul_of_nonneg_right (add_le_add_left h _) (by positivity))))

theorem decode_mono : Monotone (decode (K := K) (D := D)) := by
  intro r t h
  exact sub_le_sub (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Fin.le_def.mp h)) (by positivity)) le_rfl

theorem decode_box (hd : 1 ≤ D) (n : Grid K D) : |decode n| ≤ 2*K := by
  have h : (n.val : ℝ) ≤ scale K D := by exact_mod_cast Nat.le_of_lt_succ n.isLt
  have h' : 0 < 16 * (D : ℝ) := by positivity
  have he : (scale K D : ℝ) = (4*K)*(16*D) := by simp [scale]
  rw [he] at h
  have hu := (div_le_iff₀ h').mpr h
  unfold decode
  have : 0 ≤ (n.val : ℝ) / (16*D) := by positivity
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem mesh (hd : 1 ≤ D) (hx : |x| ≤ 2*K) :
    |x - decode (code K D x)| ≤ 1/(16*(D:ℝ)) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  have h' : 0 < 16 * (D : ℝ) := by positivity
  have hn : 0 ≤ x+2*K := by linarith
  have he : (x+2*K)*(16*D) ≤ (scale K D : ℝ) := by
    simp only [scale,Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (by linarith) h'.le
  unfold decode code
  simp only [min_eq_left (Nat.floor_le_of_le he)]
  have hf := Nat.floor_le (mul_nonneg hn h'.le)
  have hg := Nat.lt_floor_add_one ((x+2*K)*(16*D))
  have hle := (div_le_iff₀ h').mpr hf
  have hup : x+2*K ≤ (⌊(x+2*K)*(16*D)⌋₊:ℝ)/(16*D) + 1/(16*(D:ℝ)) := by
    rw [← add_div,le_div_iff₀ h']
    exact hg.le
  rw [abs_of_nonneg (by linarith)]
  linarith

end VASS.Linear.Edit
