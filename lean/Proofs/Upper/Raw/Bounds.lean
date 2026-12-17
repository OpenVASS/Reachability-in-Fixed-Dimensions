import Proofs.Upper.Linear.Read
import Statements.Raw

namespace VASS.Ordinary.Raw

open Rounding

variable {d p q b t : ℕ} {I : Type} [Fintype I] {C : I → List (Arc d)}
    {G W T w u v : List (Arc d)} {x y z : Config d} {n m : I → ℕ} {S : Finset (Fin d)}

theorem total_le (hs : single C ≤ b) (hn : ∀ i, n i ≤ t*t) :
    total C n ≤ t*t*b := by
  refine le_trans ?_ (Nat.mul_le_mul_left (t*t) hs)
  unfold single total
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hn i)

theorem reserve_le (ht : 0 < t) (hs : single C ≤ b)
    (hT : T.length ≤ b) (hW : W.length ≤ b) (hn : ∀ i, n i ≤ t*t) :
    reserve b t T W C n ≤ t*depthFactor b := by
  have h := Nat.div_le_div_right (c := t) (total_le hs hn)
  rw [mul_assoc,Nat.mul_div_cancel_left _ ht] at h
  have hb := Nat.le_mul_of_pos_left b ht
  rw [reserve,depthFactor,← mul_assoc t _ b,← mul_assoc t _ b,mul_comm t 6,mul_assoc 6]
  exact Nat.mul_le_mul_right _ (by omega)

theorem end_sum (hu : u.length ≤ t*endFactor b) (hv : v.length ≤ t*endFactor b)
    (hT : T.length ≤ b) : u.length + v.length + t*T.length ≤ t*(2*endFactor b+b) := by
  rw [mul_add,← mul_assoc t 2,mul_comm t 2,mul_assoc 2]
  have := Nat.mul_le_mul_left t hT
  omega

end VASS.Ordinary.Raw
