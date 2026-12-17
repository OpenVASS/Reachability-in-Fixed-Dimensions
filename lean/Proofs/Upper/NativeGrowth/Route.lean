import Proofs.Upper.NativeGrowth.Blocks

namespace VASS.Ordinary.Travel

variable {N h k e a b c d L V M n m X : ℕ}

namespace Thin

theorem height_step (hd : Thin N h d) (hl : Thin N h L) (hv : Thin N h V)
    (hx : Thin N h X) (hb : Thin N h b) :
    Thin N (h+(5*d+50))
      (b + d*(priceSize d L V*X) + storedSize d L b * (d*(priceSize d L V*V))) := by
  have hm := price hd hl hv
  have hu := hd.mul (hm.mul hx)
  have ht := (hl.store (d := d) hb).mul (hd.mul (hm.mul hv))
  exact ((hb.add hu).add ht).mono (by omega)

theorem stages_bound (hd : Thin N h d) (hl : Thin N h L) (hv : Thin N h V)
    (hx : Thin N h X) (n : ℕ) :
    Thin N (h+n*(5*d+50)) (stages d L V X n) := by
  induction n with
  | zero => simpa [stages] using hx
  | succ n ih =>
    have he := Nat.le_add_right h (n*(5*d+50))
    rw [Nat.succ_mul,← add_assoc]
    exact height_step (hd.mono he) (hl.mono he) (hv.mono he) (hx.mono he) ih

theorem height_update (hd : Thin N h d) (hl : Thin N h L) (hv : Thin N h V)
    (hx : Thin N h X) : Thin N (h+(d+1)*(5*d+50)) (height d L V X + V) := by
  rw [Nat.succ_mul]
  exact ((stages_bound hd hl hv hx d).add hv).mono (by omega)

theorem route (hd : Thin N h d) (hl : Thin N h L) (hv : Thin N h V)
    (hx : Thin N h X) (n : ℕ) :
    Thin N (h+n*((d+1)*(5*d+50))) (routeHeight d L V X n) := by
  induction n generalizing X h with
  | zero => simpa [routeHeight] using hx
  | succ n ih =>
    have he := Nat.le_add_right h ((d+1)*(5*d+50))
    rw [Nat.succ_mul,Nat.add_comm (n*_ ),← add_assoc]
    exact ih (hd.mono he) (hl.mono he) (hv.mono he) (height_update hd hl hv hx)

end Thin

theorem route_polynomial : RoutePolynomial := by
  intro d L V X n
  have h : 2 ≤ 2+d+L+V+X := by omega
  have he := Thin.route (Thin.basic (h := 0) h (by omega : d ≤ _))
    (Thin.basic h (by omega : L ≤ _)) (Thin.basic h (by omega : V ≤ _))
    (Thin.basic h (by omega : X ≤ _)) n
  rw [Nat.zero_add] at he
  exact he.size

end VASS.Ordinary.Travel
