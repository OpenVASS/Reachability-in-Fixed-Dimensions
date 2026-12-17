import Proofs.Upper.Dyadic.Grid

namespace VASS.Ordinary.Raw.Dyadic

variable {k F m n P a b c D N x y i j r s E U : ℕ}

theorem count_bound (hp : 0 < P) : P*P*count P m ≤ 2*allowance P + period P m := by
  have h := index hp (j := (m+1)*P)
  rw [finish] at h
  unfold count period
  rw [mul_left_comm]
  omega

theorem estimate (hi : P*P*j ≤ allowance P + r) (hr : r ≤ D)
    (hn : P*P*N ≤ 2*allowance P + D) :
    P*P*drift D N j r ≤ D*(2*allowance P + r) := by
  have h₁ : P*P*(D*j) ≤ D*(2*allowance P + r) := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have h₂ : P*P*(r*N) ≤ D*(2*allowance P + r) := by
    rw [mul_left_comm]
    apply le_trans (Nat.mul_le_mul_left _ hn)
    rw [mul_add,mul_add D,mul_comm r D]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hr) _
  have h₃ : (((P*P*(D*j) : ℕ) : ℤ) - ((P*P*(r*N) : ℕ) : ℤ)).natAbs ≤
      D*(2*allowance P + r) := by omega
  rw [Int.natCast_mul,Int.natCast_mul (P*P),← mul_sub,Int.natAbs_mul,Int.natAbs_natCast,
    Int.natCast_mul,Int.natCast_mul] at h₃
  exact h₃

theorem mirror (hj : j ≤ N) (hr : r ≤ D) :
    drift D N j r = drift D N (N-j) (D-r) := by
  rw [drift,drift,Int.natCast_sub hj,Int.natCast_sub hr,
    show (D : ℤ)*(N-(j : ℤ))-((D : ℤ)-r)*N = -((D : ℤ)*j-r*(N : ℤ)) by ring,
    Int.natAbs_neg]

theorem deviation (hp : 0 < P) (hj : j ≤ count P m) :
    let D := period P m
    let r := point P m j
    P*P*drift D (count P m) j r ≤ D*(2*allowance P + min r (D-r)) := by
  dsimp only
  rcases le_total j ((m+1)*P) with h|h
  · rw [lpoint h]
    have hx := bottom h
    have hy : left P j ≤ period P m - left P j := by unfold period;omega
    rw [min_eq_left hy]
    exact estimate (index hp) (by omega) (count_bound hp)
  · let i := count P m - j
    have hi : i ≤ (m+1)*P := by unfold i count;omega
    have hx := bottom hi
    have hy : left P i ≤ period P m - left P i := by unfold period;omega
    rw [rpoint h]
    change P*P*drift _ _ _ (period P m - left P i) ≤
      period P m*(2*allowance P + min (period P m - left P i) (period P m - (period P m - left P i)))
    rw [mirror hj (Nat.sub_le ..),Nat.sub_sub_self (show left P i ≤ period P m by omega),
      min_eq_right hy]
    exact estimate (index hp) (by omega) (count_bound hp)

end VASS.Ordinary.Raw.Dyadic
