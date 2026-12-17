import Proofs.Upper.FaceBound.Charge

namespace VASS.Linear.Grouping
open Ordered

variable {d : ℕ} {H K : Space d} {f g : Price d} {x y : Fin d → ℕ}

variable {J : Type} {A : J → Price d} {δ E M B : ℕ} {i : Fin d}

theorem kernel_price_bound (hd : Defines A H) (hr : RayBound A δ)
    (hf : Above H f ∨ Below H f) (hi : Vanishes H f i)
    (x : Fin d → ℕ) (hx : Kernel A x) :
    x i ≤ d*δ * (read f x).natAbs := by
  rcases hr.reduce hx with hb | ⟨v,hv,hb,⟨j,hj⟩,hs⟩
  · rw [Fintype.card_fin] at hb
    exact bounded_piece hd hi hx hb
  let y := fun k => x k - v k
  have hy : Kernel A y := fun k => by
    rw [show read (A k) y = _ from read_sub _ hs,hx k,hv k,sub_zero]
  have he (k) : y k + v k = x k := Nat.sub_add_cancel (hs k)
  have hlt : ∑ k, y k < ∑ k, x k :=
    Finset.sum_lt_sum (fun _ _ => Nat.sub_le ..)
      ⟨j,Finset.mem_univ j,by have := he j;omega⟩
  have ih := kernel_price_bound hd hr hf hi y hy
  have hd' : 0 < d := Nat.zero_lt_of_lt j.isLt
  have hv' := bounded_piece hd hi hv (hb.mono (Nat.le_mul_of_pos_left δ hd'))
  have hc : read f x = read f y + read f v := by rw [← read_add];simp only [he]
  rw [hc,charge_add hd hf hy hv,Nat.mul_add,← he i]
  exact Nat.add_le_add ih hv'
termination_by ∑ k, x k

end VASS.Linear.Grouping
