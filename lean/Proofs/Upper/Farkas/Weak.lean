import Statements.Farkas
import Proofs.Upper.Gains.Eliminate

/-! In the non-strict version the constraints may have prescribed
right sides. A positive integer variable scales all of them together.
After eliminating one column the tight ratio itself is allowed. -/

namespace VASS.Linear.Farkas

open Gordan

theorem weak_step {X : Type} {R : Finset X} {a b : X → ℤ}
    (hb : ∀ i ∈ R, a i ≤ 0 → 0 ≤ b i)
    (hg : ∀ p ∈ R, 0 < a p → ∀ n ∈ R, a n < 0 → b p * a n ≤ a p * b n) :
    ∃ r t : ℕ, 0 < r ∧ ∀ i ∈ R, 0 ≤ (r : ℤ)*b i + t*a i := by
  by_cases h : ∀ i ∈ R, 0 ≤ b i
  · exact ⟨1,0,by decide,by simpa using h⟩
  push Not at h
  obtain ⟨j,hj,he⟩ := h
  have hj' : 0 < a j := lt_of_not_ge (fun g => he.not_ge (hb j hj g))
  let P := R.filter fun i => 0 < a i
  obtain ⟨p,hp,hm⟩ := Finset.exists_min_image P (fun i => (b i : ℚ)/a i)
    ⟨j,Finset.mem_filter.mpr ⟨hj,hj'⟩⟩
  obtain ⟨hp',hap⟩ := Finset.mem_filter.mp hp
  have hm' (i) (hi : i ∈ R) (h₁ : 0 < a i) : b p * a i ≤ a p * b i := by
    have e := hm i (Finset.mem_filter.mpr ⟨hi,h₁⟩)
    have e' := (div_le_div_iff₀ (by exact_mod_cast hap : (0 : ℚ) < a p)
      (by exact_mod_cast h₁ : (0 : ℚ) < a i)).mp e
    rw [mul_comm (a p)]
    exact_mod_cast e'
  have hbp : b p ≤ 0 := by
    by_contra! he'
    exact (mul_pos he' hj').not_ge
      ((hm' j hj hj').trans (mul_nonpos_of_nonneg_of_nonpos hap.le he.le))
  refine ⟨(a p).toNat,(-b p).toNat,by omega,?_⟩
  intro i hi
  rw [Int.toNat_of_nonneg hap.le,Int.toNat_of_nonneg (neg_nonneg.mpr hbp),
    neg_mul,← sub_eq_add_neg,sub_nonneg]
  rcases lt_trichotomy (a i) 0 with hn|hn|hn
  · exact hg p hp' hap i hi hn
  · rw [hn,mul_zero]
    exact mul_nonneg hap.le (hb i hi hn.le)
  exact hm' i hi hn

variable {I J : Type} [Fintype I] [Fintype J] {A : J → I → ℤ} {b : I → ℤ}

/-- Residual margin on one combination of rows. -/
def margin (A : J → I → ℤ) (b : I → ℤ) (x : J → ℕ) (m : ℕ) (y : I → ℕ) :=
  tally A x y - (m : ℤ)*read b y

theorem margin_mix {a : I → ℤ} {y z : I → ℕ} (x : J → ℕ) (m : ℕ)
    (hp : 0 < read a y) (hn : read a z < 0) :
    margin A b x m (mix a y z) =
      (-read a z)*margin A b x m y + read a y*margin A b x m z := by
  unfold margin
  rw [tally_mix _ _ hp hn,read_mix _ hp hn]
  ring

theorem margin_step [DecidableEq J] (x : J → ℕ) (y : I → ℕ) (m r t : ℕ) (j : J) :
    margin A b (fun k => r*x k + t*basis j k) (r*m) y =
      (r : ℤ)*margin A b x m y + t*read (A j) y := by
  unfold margin
  rw [tally_step,Int.natCast_mul]
  ring

end VASS.Linear.Farkas
