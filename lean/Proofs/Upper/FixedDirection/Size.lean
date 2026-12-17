import Proofs.Upper.FixedDirection.Project

namespace VASS.Ordinary.Travel.Layer

variable {d p q r k m n L V l z : ℕ} {G w u v : List (Arc d)}
    {a : Arc d} {c : ℕ → Check d} {x : Row d} {j : Check d}
variable {s t o e : List (Event d)} {f : Check d → List (Arc d)}
variable {S I : Finset (Fin d)} {i : Fin d} {H Q N T R W X : ℕ} {b y : Row d}


def expanded (N : ℕ) := (N+1)*N + N*2

def allowance (K : ℕ) := (K+2)^(2^8)

theorem expands (hN : 2 ≤ N) : N+1 ≤ expanded N := by
  have := Nat.le_mul_of_pos_right (N+1) (show 0 < N by omega)
  unfold expanded
  omega

theorem room (hN : 2 ≤ N) (ht : T+Q ≤ 2^N) : T+(Q+N) ≤ 2^expanded N := by
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (expands hN))
  rw [pow_succ]
  have := pow_two_ge N
  omega

theorem expanded_bound (hN : 2 ≤ N) (K : ℕ) : Poly (K+2) N 3 (expanded N) := by
  have hn := Poly.base (by omega : 2 ≤ K+2) hN
  exact (hn.inc.mul hn).add (hn.mul hn.two)

theorem enlarged_peak (hN : 2 ≤ N) {K : ℕ} (hw : allowance K ≤ W) :
    Peak (expanded N) X K ≤ Peak N X W := by
  have hm := hN.trans (Nat.le_of_succ_le (expands hN))
  have hb : 2 ≤ K+2 := by omega
  have ht := Tall.peak hb hm (peak_mono (X := X) hm (Nat.le_add_right K 2))
  have he := ht.subst (expanded_bound hN K) (Tall.initial (X := X) hb hN)
  exact (he.mono (by decide : _ ≤ 8)).size.trans (peak_mono hN hw)

theorem slope_le {K : ℕ} (hw : allowance K ≤ W) : K ≤ W :=
  (Nat.le_add_right K 2).trans ((Nat.le_self_pow (by positivity) _).trans hw)

theorem enlarged_extra (hN : 2 ≤ N) {K : ℕ} (hw : allowance K ≤ W) :
    K*(Q+N) + (expanded N)^K ≤ W*Q + N^W := by
  have hb : 2 ≤ K+2 := by omega
  have ht := (expanded_bound hN K).pow (Thin.basic (h := 0) hb (Nat.le_add_right K 2))
  have hm := ((Poly.constant hb hN (Nat.le_add_right K 2)).mul (Poly.base hb hN)).add ht
  rw [Nat.mul_add,Nat.add_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (slope_le hw))
    ((hm.mono (by decide : _ ≤ 8)).size.trans (Nat.pow_le_pow_right (by omega) hw))

end VASS.Ordinary.Travel.Layer
