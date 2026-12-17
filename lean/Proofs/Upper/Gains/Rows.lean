import Statements.Gordan
import Proofs.Upper.Linear.Ratio

/-! An eliminated row is represented by nonnegative integer weights on
the original rows. The combination of two opposite signs cancels one
column and preserves each earlier weak inequality. -/

namespace VASS.Linear.Gordan

variable {I J : Type} [Fintype I] [Fintype J]
    {A : J → I → ℤ} {y z : I → ℕ} {s : Finset J} {j : J}

def tally (A : J → I → ℤ) (x : J → ℕ) (y : I → ℕ) :=
  read (fun k => read (A k) y) x

def eligible (A : J → I → ℤ) (s : Finset J) (y : I → ℕ) :=
  (∃ i, 0 < y i) ∧ ∀ k ∉ s, read (A k) y ≤ 0

def mix (a : I → ℤ) (y z : I → ℕ) :=
  fun i => (-read a z).toNat*y i + (read a y).toNat*z i

theorem read_mix {a : I → ℤ} (b : I → ℤ)
    (hp : 0 < read a y) (hn : read a z < 0) :
    read b (mix a y z) = (-read a z)*read b y + read a y*read b z := by
  unfold mix
  rw [read_add,read_smul,read_smul,Int.toNat_of_nonneg hp.le,
    Int.toNat_of_nonneg (neg_nonneg.mpr hn.le)]

theorem tally_mix (A : J → I → ℤ) (x : J → ℕ) {a : I → ℤ}
    (hp : 0 < read a y) (hn : read a z < 0) :
    tally A x (mix a y z) = (-read a z)*tally A x y + read a y*tally A x z := by
  have h (w : I → ℕ) : tally A x w = ∑ k, read (A k) w * x k := rfl
  rw [h,h,h,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [read_mix _ hp hn,add_mul,mul_assoc,mul_assoc]

omit [Fintype J] in
theorem eligible.remove [DecidableEq J] (hy : eligible A (insert j s) y)
    (he : read (A j) y ≤ 0) : eligible A s y := by
  refine ⟨hy.1,fun k hk => ?_⟩
  by_cases h : k = j
  · exact h.symm ▸ he
  exact hy.2 k (by simp [h,hk])

omit [Fintype J] in
theorem eligible.combine [DecidableEq J] (hy : eligible A (insert j s) y)
    (hz : eligible A (insert j s) z) (hp : 0 < read (A j) y) (hn : read (A j) z < 0) :
    eligible A s (mix (A j) y z) := by
  constructor
  · obtain ⟨i,hi⟩ := hy.1
    exact ⟨i,Nat.add_pos_left (Nat.mul_pos (show 0 < (-read (A j) z).toNat by omega) hi) _⟩
  · intro k hk
    rw [read_mix _ hp hn]
    by_cases h : k = j
    · subst k
      exact le_of_eq (by ring)
    have hm : k ∉ insert j s := by simp [h,hk]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hn.le) (hy.2 _ hm))
      (mul_nonpos_of_nonneg_of_nonpos hp.le (hz.2 _ hm))

def basis [DecidableEq J] (j : J) : J → ℕ := fun k => if k = j then 1 else 0

theorem read_basis [DecidableEq J] (a : J → ℤ) (j : J) : read a (basis j) = a j := by
  simp [read,basis]

theorem tally_step [DecidableEq J] (A : J → I → ℤ) (x : J → ℕ) (y : I → ℕ)
    (r t : ℕ) (j : J) :
    tally A (fun k => r*x k + t*basis j k) y =
      (r : ℤ)*tally A x y + t*read (A j) y := by
  unfold tally
  rw [read_add,read_smul,read_smul,read_basis]

end VASS.Linear.Gordan
