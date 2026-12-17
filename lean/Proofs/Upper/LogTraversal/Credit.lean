import Proofs.Upper.LogTraversal.Interval

namespace VASS.Ordinary.Raw.Dyadic

open Rounding
variable {d k F m D N r s a b j M U E : ℕ} {G T W w u v : List (Arc d)}
    {x y : Config d} {i l : Fin d} {S : Finset (Fin d)}
    {I : Type} [Fintype I] {C : I → List (Arc d)} {n : I → ℕ}
    {t : ℕ → ℕ}

theorem linear_credit {X Y : ℕ} {u v a b : ℤ}
    (hD : 0 < D) (hr : r ≤ D) (he : (Y : ℤ) = X + (N : ℤ)*a + v + b)
    (h₁ : ((D : ℤ)*u-(r : ℤ)*v).natAbs ≤ D*M) (ha : a.natAbs ≤ M) (hb : b.natAbs ≤ M)
    (hg : D*E + drift D N j r * M + D*M + D*M ≤ (D-r)*X + r*Y) :
    (E : ℤ) ≤ X + (j : ℤ)*a + u := by
  have h₂ : (((D : ℤ)*j-(r : ℤ)*N)*a).natAbs ≤ drift D N j r*M := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ ha
  have h₃ : ((r : ℤ)*b).natAbs ≤ D*M := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul hr hb
  apply le_of_mul_le_mul_left _ (show 0 < (D : ℤ) by omega)
  rw [mul_comm _ (E : ℤ),← Int.natCast_mul]
  have h : (D : ℤ)*(X + (j : ℤ)*a + u) =
      (((D-r)*X + r*Y : ℕ) : ℤ) + ((D : ℤ)*j-r*(N : ℤ))*a +
      ((D : ℤ)*u-r*v) - (r : ℤ)*b := by
    rw [Int.natCast_add,Int.natCast_mul,Int.natCast_sub hr,Int.natCast_mul,he]
    ring
  rw [h, Nat.mul_comm E D]
  omega

theorem enough (hb : D*E ≤ (D*2+(s-r)*2^m)*(k*k))
    (hc : (D*4 + drift D N j r + (s-r)*2^m)*(k*k) ≤ U) :
    D*E + drift D N j r*(k*k) + D*(k*k) + D*(k*k) ≤ U := by
  apply le_trans _ hc
  rw [show (D*4 + drift D N j r + (s-r)*2^m)*(k*k) =
    (D*2+(s-r)*2^m)*(k*k) + drift D N j r*(k*k) + D*(k*k) + D*(k*k) by ring]
  omega

theorem unchanged {X Y : ℕ} {u v b : ℤ}
    (hD : 0 < D) (hr : r ≤ D) (he : (Y : ℤ) = X + v + b)
    (h₁ : ((D : ℤ)*u-(r : ℤ)*v).natAbs ≤ D*(k*k))
    (hk : 0 < k) (hb : b.natAbs ≤ k*k) (hd : reserve k F ≤ min X Y) :
    (k : ℤ) ≤ X + u := by
  have hh := Nat.le_mul_of_pos_left k hk
  rw [reserve,mul_assoc] at hd
  have h : (k : ℤ) ≤ X + (r : ℤ)*0 + u := by
    apply interpolate_lower (p := D) (k := r) (v := v)
      (E := ((k*k : ℕ) : ℤ)) (by omega) (by omega) (by omega)
    · omega
    · rw [mul_zero];omega
    · rw [← Int.natCast_mul];omega
  rwa [mul_zero,add_zero] at h

end VASS.Ordinary.Raw.Dyadic
