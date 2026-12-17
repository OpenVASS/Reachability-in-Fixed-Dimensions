import Statements.GapPorts
import Proofs.Upper.Box.Slacks

/-! The right side contributes R once. Coarse bounds quadratic in
the matrix size suffice since the next endpoint of a gap can be a
fixed power of the current one. -/

namespace VASS.Ordinary.Raw.Chain

open Linear

variable {d B T b t k : ℕ} {s r : Chain d} {x y a e : Stocking d} {J : Journey d}

variable {L N M i j : ℕ} {u v : Chain d} {K : Journey d}


namespace Gap

variable {A C D P R U W : ℕ}

theorem exp (n : ℕ) : n ≤ 2^n := (Nat.lt_two_pow_self).le

theorem exp_mono (h : i ≤ j) : (2:ℕ)^i ≤ 2^j := Nat.pow_le_pow_right (by decide) h

def boxBits (N : ℕ) := (4*N+3)*N

def extra (N : ℕ) := N+(4*N+boxBits N)+1

theorem box_bound (hi : i ≤ N) (hj : j ≤ N) :
    box (i+2*j) j (2^N) ≤ 2^(boxBits N) := by
  apply le_trans (box_mono (show i+2*j ≤ 3*N by omega) hj le_rfl)
  unfold box boxBits
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have ha : (3*N+1)*2^N ≤ 2^(4*N+1) := by
    rw [show 4*N+1 = 3*N+1+N by omega,pow_add]
    exact Nat.mul_le_mul_right _ (exp _)
  rw [show 4*N+3 = 4*N+1+2 by omega,pow_add]
  have : 0 < (2:ℕ)^(4*N+1) := Nat.pow_pos (by decide)
  omega

theorem factor_bound (hi : i ≤ N) (hj : j ≤ N) :
    coefficientFactor i j (2^N) ≤ 2^(4*N+boxBits N) ∧
    i*box i j (2^N) ≤ 2^(4*N+boxBits N) := by
  have he := box_bound hi hj
  constructor
  · unfold coefficientFactor
    rw [← mul_assoc,pow_add]
    refine Nat.mul_le_mul ?_ he
    rw [show 4*N = N+3*N by omega,pow_add]
    exact Nat.mul_le_mul (hj.trans (exp _)) ((show i+2*j ≤ 3*N by omega).trans (exp _))
  · rw [pow_add]
    exact Nat.mul_le_mul ((show i ≤ 4*N by omega).trans (exp _))
      ((box_mono (Nat.le_add_right i (2*j)) le_rfl le_rfl).trans he)

theorem combined_bound (hi : i ≤ N) (hj : j ≤ N) (hr : 2*extra N ≤ R) :
    2^(R+N)*coefficientFactor i j (2^N) + 2^(R+N)*(i*box i j (2^N)) ≤ portLimit R := by
  obtain ⟨ha,hb⟩ := factor_bound hi hj
  apply le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ ha) (Nat.mul_le_mul_left _ hb))
  rw [← mul_two,← pow_add,← pow_succ]
  apply exp_mono
  unfold extra at hr
  omega

theorem extra_le (hn : 0 < N) : 2*extra N ≤ 64*N*N := by
  have he := Nat.le_mul_of_pos_left N hn
  unfold extra boxBits
  rw [add_mul, mul_assoc 4, mul_assoc 64]
  omega

end Gap
end VASS.Ordinary.Raw.Chain
