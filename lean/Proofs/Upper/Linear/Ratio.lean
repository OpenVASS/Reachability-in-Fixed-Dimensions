import Statements.Cones
import Proofs.Upper.Linear.Read
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat

/-! A positive coordinate of least ratio gives an exact elimination
without introducing rational variables into the resulting system. -/

namespace VASS.Linear

variable {I : Type} [Fintype I] {x v : I → ℕ} {z : I → ℤ}

def support (x : I → ℕ) := Finset.univ.filter fun i => 0 < x i

@[simp] theorem mem_support (i : I) : i ∈ support x ↔ 0 < x i := by simp [support]

theorem support_drop (h : ∀ i, x i = 0 → v i = 0)
    {i : I} (hi : 0 < x i) (hv : v i = 0) : (support v).card < (support x).card := by
  apply Finset.card_lt_card
  constructor
  · intro j hj
    rw [mem_support] at *
    exact Nat.pos_of_ne_zero (fun e => hj.ne' (h j e))
  · intro g
    have e := g (mem_support i |>.mpr hi)
    simp [hv] at e

theorem least_ratio (x : I → ℕ) (h : ∃ i, 0 < z i) :
    ∃ i, 0 < z i ∧ ∀ j, (x i : ℤ)*z j ≤ z i*x j := by
  let s := Finset.univ.filter (fun j => 0 < z j)
  obtain ⟨k,hk⟩ := h
  have hs : s.Nonempty := ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  obtain ⟨i,hi,e⟩ := Finset.exists_min_image s (fun j => (x j : ℚ)/z j) hs
  have hp := (Finset.mem_filter.mp hi).2
  refine ⟨i,hp,fun j => ?_⟩
  by_cases h₁ : 0 < z j
  · have h₂ := e j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,h₁⟩)
    have h₃ := (div_le_div_iff₀ (by exact_mod_cast hp : (0 : ℚ) < z i)
      (by exact_mod_cast h₁ : (0 : ℚ) < z j)).mp h₂
    rw [mul_comm (z i)]
    exact_mod_cast h₃
  · exact (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (le_of_not_gt h₁)).trans
      (mul_nonneg hp.le (Int.natCast_nonneg _))

theorem least_ratio_nat (x : I → ℕ) (h : ∃ i, 0 < v i) :
    ∃ i, 0 < v i ∧ ∀ j, x i*v j ≤ v i*x j := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨i,hi,e⟩ := least_ratio (z := fun j => (v j : ℤ)) x ⟨k,by dsimp only;omega⟩
  refine ⟨i,by exact_mod_cast hi,fun j => ?_⟩
  exact_mod_cast e j

end VASS.Linear
