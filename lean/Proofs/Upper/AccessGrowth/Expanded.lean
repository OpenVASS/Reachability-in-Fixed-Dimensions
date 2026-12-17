import Proofs.Upper.AccessGrowth.Data

/-! Only the bit length of the prefix request enters the new size.
Even the case of storing a coordinate uses the same large size. -/

namespace VASS.Ordinary.Travel

variable {N W M h k e a b c d L V n m X Y l z : ℕ} {P : Limits}


namespace Limits

theorem larger_ge (P : Limits) (d l z N : ℕ) : N ≤ P.larger d l z N := Nat.le_add_left ..

theorem Bounded.larger (hp : P.Bounded W) (h : Data d l z W) (hN : 2 ≤ N) :
    Poly W N 27 (P.larger d l z N) := by
  have hn := Poly.base h.big hN
  have hf := Poly.constant h.big hN hp.1
  have ha := Poly.bound h.big hN (hp.2 N hN).1
  have hv := hn.one.add hn
  have hl : Poly W N 23 (N * Store.width (first d l z N)) :=
    hn.mul (hn.two.mul (h.first hN)).inc
  have ht : Poly W N 4 (Nat.size (P.need N)) :=
    (((hn.one.add hf).add ((ha.add hn).add hv)).add hn).lower (bit_amount ..)
  exact (((hl.add (ha.add hv)).add ht).add hn).mono (by decide)

theorem Bounded.extra (hp : P.Bounded W) (h : Data d l z W) (hN : 2 ≤ N) :
    Poly W N 34 ((P.next d l z).extra N) := by
  have hn := Poly.base h.big hN
  have hf := Poly.constant h.big hN hp.1
  have ha := Poly.bound h.big hN (hp.2 N hN).1
  have hv := hn.one.add hn
  have hu := h.first hN
  have hl := hp.larger h hN
  have hr := Poly.bound h.big (hN.trans (P.larger_ge d l z N))
    (hp.2 _ (hN.trans (P.larger_ge d l z N))).1
  have hd := (hr.subst hl).add hu
  have ht := ((hf.mul ((ha.add hn).add hv)).add hd).add (hv.add ha)
  exact ((((hu.mul hv).add (h.depth hN)).add hd).add ht).mono (by decide)

theorem Bounded.entrance (hp : P.Bounded W) (h : Data d l z W) (hN : 2 ≤ N) :
    Tall W N X 33 (P.entrance d l z N X) := by
  have hn := Poly.base h.big hN
  have hx : Tall W N X 0 X := Tall.initial h.big hN
  have hl := hp.larger h hN
  have hr := Tall.peak h.big (hN.trans (P.larger_ge d l z N))
    ((hp.2 _ (hN.trans (P.larger_ge d l z N))).2 X)
  have ht := (hr.subst hl hx).add ((h.first hN).tall X)
  exact ((ht.add (hn.one.tall X)).add (hn.tall X)).add hx

theorem Bounded.peak (hp : P.Bounded W) (h : Data d l z W) (hN : 2 ≤ N) :
    Tall W N X 40 ((P.next d l z).peak N X) := by
  have hn := Poly.base h.big hN
  have hy := hp.entrance (X := X) h hN
  have hf := Tall.peak h.big hN ((hp.2 _ hN).2 (P.entrance d l z N X))
  have ht := hf.subst hn hy
  have hr := h.route hN hy
  exact (((hy.add ht).add hr).add (hn.one.tall X)).mono (by decide)

end Limits
end VASS.Ordinary.Travel
