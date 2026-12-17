import Proofs.Upper.FaceBound.Homogeneous
import Proofs.Upper.Dual.Bound
import Proofs.Upper.Ordered.Price

namespace VASS.Linear.Grouping
open Ordered

variable {d : ℕ} {H K : Space d} {f g : Price d} {x y : Fin d → ℕ}

variable {J : Type} {A : J → Price d} {δ E M B : ℕ} {i : Fin d}

theorem level_readings (hd : Defines A H) (ha : Fits M A) (hx : Level H E x) :
    SmallReadings (d*M*E) A x := by
  obtain ⟨r,hr,he⟩ := hx
  intro j
  have ht := (hd _).mp he j
  rw [evaluate_sub,price_mark,sub_eq_zero] at ht
  apply Ordinary.abs_to_nat
  rw [ht,Nat.cast_mul]
  simpa only [Fintype.card_fin,evaluate] using abs_price_sum (ha j) hr

variable [Fintype J]

theorem level_split (hd : Defines A H) (hm : 1 ≤ M) (ha : Fits M A) (hx : Level H E x) :
    ∃ u v, Bounded (residualSize d (Fintype.card J) M E) u ∧ Kernel A v ∧
      ∀ j, u j + v j = x j := by
  obtain ⟨u,hu,he,hb⟩ := linear_rhs ha hm (level_readings hd ha hx)
  rw [Fintype.card_fin] at hb
  refine ⟨u,fun j => x j - u j,hb,fun j => ?_,fun j => Nat.add_sub_of_le (hu j)⟩
  rw [read_sub _ hu,he,sub_self]

theorem face_estimate : FaceEstimate := by
  intro J _ d A H f M E B x hd hm ha hf hp hx hb i hi
  obtain ⟨u,v,hu,hv,he⟩ := level_split hd hm ha hx
  have hr := ha.rays
  rw [Fintype.card_fin] at hr
  have hc := kernel_price_bound hd hr hf hi v hv
  have hp' := read_bound hp hu
  rw [Fintype.card_fin] at hp'
  have hr' : read f v = read f x - read f u := by
    rw [eq_sub_iff_add_eq,add_comm,← read_add];simp only [he]
  have hcost := (Int.natAbs_sub_le (read f x) (read f u)).trans (Nat.add_le_add hb hp')
  rw [← hr'] at hcost
  rw [← he i]
  exact Nat.add_le_add (hu i) (hc.trans (Nat.mul_le_mul_left _ hcost))

end VASS.Linear.Grouping
