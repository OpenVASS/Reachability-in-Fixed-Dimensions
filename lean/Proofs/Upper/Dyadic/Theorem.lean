import Proofs.Upper.Dyadic.Drift
import Proofs.Upper.Dyadic.Weights

namespace VASS.Ordinary.Raw.Dyadic

variable {k F m n P a b c D N x y i j r s E U : ℕ}

theorem grain_pos (k F : ℕ) : 0 < grain k F := Nat.succ_pos _

theorem period_pos (hp : 0 < P) : 0 < period P m := by
  unfold period
  positivity

theorem count_pos (hp : 0 < P) : 0 < count P m := by
  unfold count
  positivity

theorem pay (hp : 0 < P)
    (h₁ : P*P*E ≤ D*(P*P*a+2*U))
    (h₂ : 4*D*(k*k) ≤ P*P*c)
    (h₃ : D*(2*a*(k*k))+U*c ≤ 2*b) : E*(k*k) ≤ b := by
  apply le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos hp hp) (by decide : 0 < 2))
  calc
    _ = (P*P*E)*(2*(k*k)) := by ring
    _ ≤ D*(P*P*a+2*U)*(2*(k*k)) := Nat.mul_le_mul_right _ h₁
    _ = P*P*(D*(2*a*(k*k)))+U*(4*D*(k*k)) := by ring
    _ ≤ P*P*(D*(2*a*(k*k)))+U*(P*P*c) := Nat.add_le_add_left (Nat.mul_le_mul_left _ h₂) _
    _ = P*P*(D*(2*a*(k*k))+U*c) := by ring
    _ ≤ P*P*(2*b) := Nat.mul_le_mul_left _ h₃
    _ = _ := by ring

theorem credit : Credit := by
  intro k F m P N D
  have hp : 0 < P := grain_pos ..
  refine ⟨point P m,first,last,fun j h => ⟨(advance h).1,(advance h).2.1⟩,?_⟩
  intro x y hd hf j hj r s
  obtain ⟨hr,hs,hw⟩ := advance hj
  have he := deviation hp hj.le
  exact pay hp (unit_cost hp hw he) (funding hf) (savings (hr.trans hs) hd)

end VASS.Ordinary.Raw.Dyadic
