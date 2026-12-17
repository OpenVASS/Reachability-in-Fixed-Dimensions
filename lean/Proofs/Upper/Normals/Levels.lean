import Proofs.Upper.Normals.Reading

namespace VASS.Linear.Grouping
open Ordered

variable {d : ℕ} {H K : Space d} {f g : Price d} {x y : Stock d}

variable {M N E B Q : ℕ} {S : Set (Price d)} {a b : Price d}

theorem level_iff {r y : Stock d} {z : ℤ} (hy : y-r ∈ H)
    (he : evaluate f y = (z : ℝ)) (x : Stock d) :
    x-y ∈ wall H f ↔ x-r ∈ H ∧ evaluate f x = z := by
  rw [mem_wall,evaluate_sub,he,sub_eq_zero]
  apply and_congr_left
  intro _
  constructor
  · intro hx
    rw [← sub_add_sub_cancel x y r]
    exact H.add_mem hx hy
  · intro hx
    rw [← sub_sub_sub_cancel_right x y r]
    exact H.sub_mem hx hy

theorem new_levels : NewLevels := by
  intro d H u M N hs hu hn
  obtain ⟨a,ha,hm,he⟩ := hs.hit hu
  have hne : evaluate u (liftRow a) ≠ 0 :=
    abs_pos.mp (zero_lt_one.trans_le he)
  let t (r : Stock d) (z : ℤ) := ((z : ℝ) - evaluate u r) / evaluate u (liftRow a)
  refine ⟨fun r z => r + t r z • liftRow a,?_,?_⟩
  · intro r z
    apply level_iff
    · rw [add_sub_cancel_left];exact H.smul_mem _ hm
    · rw [evaluate_add,Visits.eval_scale,div_mul_cancel₀ _ hne,add_sub_cancel]
  · intro E Q r z hr hz i
    have ht : |t r z| ≤ ((Q + d*N*E : ℕ) : ℝ) := by
      unfold t;rw [abs_div,Nat.cast_add]
      exact (div_le_self (abs_nonneg _) he).trans
        ((abs_sub ..).trans (add_le_add (lift_bound hz) (bounded_value hn hr)))
    dsimp only
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,representativeSize,Nat.cast_add,Nat.cast_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (hr i) (mul_le_mul ht (lift_bound (ha i)) (abs_nonneg _) (Nat.cast_nonneg _))

end VASS.Linear.Grouping
