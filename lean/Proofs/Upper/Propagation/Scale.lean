import Statements.Propagation
import Mathlib.Tactic.Linarith

namespace VASS.Linear.Ordered

variable {d : ℕ} {D : Finset (Fin d)} {H : Submodule ℝ (Stock d)}

theorem make_positive {X : Type} [Fintype X] (hs : Supported D H)
    (a u : X → Stock d) (ha : ∀ x, Available D (a x)) (hu : ∀ x, u x ∈ H) :
    ∃ t : ℝ, 0 < t ∧ ∀ x, Available D (t • a x + u x) := by
  let loss (x : X) (i : Fin d) := |u x i| / a x i
  have hn (x : X) (i : Fin d) : 0 ≤ loss x i :=
    div_nonneg (abs_nonneg _) ((ha x).1 i)
  have hsn (x : X) : 0 ≤ ∑ i, loss x i :=
    Finset.sum_nonneg fun i _ => hn x i
  let t := 1 + ∑ x, ∑ i, loss x i
  have ht : 0 < t := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun x _ => hsn x)
  refine ⟨t,ht,fun x => ?_⟩
  have hp (i : Fin d) (hi : i ∈ D) : 0 < (t • a x + u x) i := by
    have hl : loss x i < t := calc
      loss x i ≤ ∑ j, loss x j :=
        Finset.single_le_sum (f := loss x) (fun j _ => hn x j) (Finset.mem_univ i)
      _ ≤ ∑ y, ∑ j, loss y j :=
        Finset.single_le_sum (f := fun y => ∑ j, loss y j)
          (fun y _ => hsn y) (Finset.mem_univ x)
      _ < t := lt_add_of_pos_left _ zero_lt_one
    have hb := (div_lt_iff₀ ((ha x).2 i hi)).mp hl
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact neg_lt_iff_pos_add.mp ((neg_le_abs (u x i)).trans_lt hb)
  refine ⟨fun i => ?_,hp⟩
  by_cases hi : i ∈ D
  · exact (hp i hi).le
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hs _ (hu x) i hi,add_zero]
    exact mul_nonneg ht.le ((ha x).1 i)

end VASS.Linear.Ordered
