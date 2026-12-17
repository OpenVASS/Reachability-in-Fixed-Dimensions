import Statements.RealDual
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

namespace VASS.Linear.Program

open Matrix

variable {I J : Type} [Fintype I] [Fintype J] {A : Matrix I J ℝ} {b y z : I → ℝ}
    {c x w : J → ℝ} {s : Finset J} {R : Finset (I → ℝ)} {r t u : ℝ} {i : I} {j : J}

/-- Restore an eliminated nonnegative variable. Rows having a negative
coefficient impose upper bounds on its value. -/
theorem coordinate {X : Type} {s : Finset X} {u v : X → ℝ}
    (hb : ∀ i ∈ s, u i ≤ 0 → v i ≤ 0)
    (hc : ∀ i ∈ s, 0 < u i → ∀ j ∈ s, u j < 0 → u i * v j ≤ v i * u j) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ i ∈ s, v i ≤ t * u i := by
  by_cases h : ∀ i ∈ s, v i ≤ 0
  · exact ⟨0,le_rfl,by simpa using h⟩
  push Not at h
  obtain ⟨i,hi,hv⟩ := h
  have hu : 0 < u i := lt_of_not_ge (fun e => hv.not_ge (hb _ hi e))
  obtain ⟨p,hp,hm⟩ := Finset.exists_max_image (s.filter fun j => 0 < u j)
    (fun j => v j / u j) ⟨i,Finset.mem_filter.mpr ⟨hi,hu⟩⟩
  obtain ⟨hs,ht⟩ := Finset.mem_filter.mp hp
  refine ⟨v p / u p,(div_pos hv hu).le.trans (hm _ (Finset.mem_filter.mpr ⟨hi,hu⟩)),?_⟩
  intro j hj
  rcases lt_trichotomy (u j) 0 with hn|hz|hn
  · rw [div_mul_eq_mul_div,le_div_iff₀ ht,mul_comm (v j)]
    exact hc _ hs ht _ hj hn
  · rw [hz,mul_zero]
    exact hb _ hj hz.le
  exact (div_le_iff₀ hn).mp (hm j (Finset.mem_filter.mpr ⟨hj,hn⟩))

def Eligible (A : Matrix I J ℝ) (s : Finset J) (y : I → ℝ) :=
  0 ≤ y ∧ ∀ j ∉ s, (y ᵥ* A) j ≤ 0

noncomputable def mix (A : Matrix I J ℝ) (j : J) (y z : I → ℝ) :=
  (-(z ᵥ* A) j) • y + (y ᵥ* A) j • z

omit [Fintype J] in
theorem Eligible.mix [DecidableEq J] (hy : Eligible A (insert j s) y)
    (hz : Eligible A (insert j s) z) (hp : 0 < (y ᵥ* A) j) (hn : (z ᵥ* A) j < 0) :
    Eligible A s (Program.mix A j y z) := by
  constructor
  · intro i
    exact add_nonneg (mul_nonneg (neg_nonneg.mpr hn.le) (hy.1 i))
      (mul_nonneg hp.le (hz.1 i))
  intro k hk
  simp only [Program.mix,add_vecMul,smul_vecMul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases e : k = j
  · subst k
    linarith
  have h : k ∉ insert j s := by simp [e,hk]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hn.le) (hy.2 _ h))
    (mul_nonpos_of_nonneg_of_nonpos hp.le (hz.2 _ h))

end VASS.Linear.Program
