import Proofs.Upper.AccessGrowth.Peak

namespace VASS.Ordinary.Travel

variable {N W M h k e a b c d L V n m X Y l z : ℕ} {P : Limits}


theorem bit_amount (a b N : ℕ) : Nat.size (a*2^N + b) ≤ a+b+N := by
  rw [Nat.size_le,pow_add]
  have he : a+b < 2^(a+b) := pow_two_ge _
  have ht := Nat.mul_lt_mul_of_pos_right he (by positivity : 0 < 2^N)
  rw [Nat.add_mul] at ht
  have := Nat.le_mul_of_pos_right b (by positivity : 0 < 2^N)
  omega

structure Data (d l z W : ℕ) : Prop where
  big : 2 ≤ W
  dim : d ≤ W
  power : shortPower d ≤ W
  height : (d+1)*(5*d+50) ≤ W
  list : nativeSize d l z ≤ W
  budget : listBudget d l z ≤ W
  slope : routeSlope d l z ≤ W

namespace Data

theorem mono (h : Data d l z W) (he : W ≤ M) : Data d l z M :=
  ⟨h.big.trans he,h.dim.trans he,h.power.trans he,h.height.trans he,h.list.trans he,
    h.budget.trans he,h.slope.trans he⟩

theorem depth (h : Data d l z W) (hN : 2 ≤ N) : Poly W N 16 (Limits.depth d l z N) := by
  have hn := Poly.base h.big hN
  have hm := Poly.constant h.big hN h.budget
  have hl := Poly.constant h.big hN h.list
  have hs := Poly.constant h.big hN h.slope
  have hv := hn.one.add hn
  have hc : Poly W N 4 (connections N N (nativeSize d l z)) :=
    hl.mul (hn.two.mul (hn.mul hv))
  have hbit : Nat.size ((1+routeSlope d l z)*2^N) ≤ 1+routeSlope d l z+N := by
    simpa only [Nat.add_zero] using bit_amount (1+routeSlope d l z) 0 N
  have hr := (((hn.one.add hs).add hn).lower hbit).mul (hm.mul hc)
  have ht : Poly W N 9 (visitCost d N N l z (2^N)) :=
    ((hm.add hr).add (hn.mul hv)).add hv
  exact ((hn.inc.mul ht).add hn).mono (by decide)

theorem first (h : Data d l z W) (hN : 2 ≤ N) : Poly W N 20 (Limits.first d l z N) := by
  have hn := Poly.base h.big hN
  have hp : Thin W 0 (shortPower d) := Thin.basic h.big h.power
  exact (((((hn.two.mul hn).add hn).add (h.depth hN)).add hn.two.inc).pow hp).mono (by decide)

theorem route (h : Data d l z W) (hN : 2 ≤ N) (hy : Tall W N X k Y) :
    Tall W N X (max 4 k + 2) (routeHeight d N N Y (N+1)) := by
  have hn := Poly.base h.big hN
  have hd := Poly.constant h.big hN h.dim
  have he := hn.inc.mul (Poly.constant h.big hN h.height)
  have hbase := ((((hn.two.add hd).add hn).add hn).mono (by decide : _ ≤ 4)).tall X
  have ht : Thin (2+d+N+N+Y) ((N+1)*((d+1)*(5*d+50))) (routeHeight d N N Y (N+1)) :=
    ⟨by omega,route_polynomial ..⟩
  exact (Tall.transform ht (hbase.add hy) he).mono (by omega)

end Data
end VASS.Ordinary.Travel
