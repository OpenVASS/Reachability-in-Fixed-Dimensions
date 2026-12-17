import Proofs.Upper.NativeGrowth.Route

namespace VASS.Ordinary.Travel

variable {N h k e a b c d L V M n m X : ℕ}

namespace Thin

theorem ladder_bound (hl : Thin N h L) (hv : Thin N h V) (hm : Thin N h M) (n : ℕ) :
    Thin N (h+n*(shortPower d+d+20)) (ladder d L V M n) := by
  induction n with
  | zero => simpa [ladder] using hm
  | succ n ih =>
    have he := Nat.le_add_right h (n*(shortPower d+d+20))
    have ht := (hl.mono he).store (d := d) ih
    have ha := ht.short (d := d) (hv.mono (by omega)) (hm.inc.mono (by omega))
    rw [Nat.succ_mul,← add_assoc]
    exact (ih.add ha).inc.mono (by omega)

theorem lift (hl : Thin N h L) (hv : Thin N h V) (hm : Thin N h M) :
    Thin N (h+d*(shortPower d+d+20)+d+4) (liftSize d L V M) :=
  (hl.mono (Nat.le_add_right ..)).store (ladder_bound hl hv hm d)

theorem ends (hl : Thin N h L) (hv : Thin N h V) (hm : Thin N h M) :
    Thin N (h+accessGrade d) (endSize d L V M) := by
  have ht := hl.lift (d := d) hv hm
  have he := ht.short (d := d) (hv.mono (by omega)) (hm.inc.mono (by omega))
  exact he.mono (by unfold accessGrade;rw [Nat.succ_mul];omega)

theorem lifted (hl : Thin N h L) (hv : Thin N h V) (hm : Thin N h M) :
    Thin N (h+accessGrade d) (liftSize d L V M) :=
  (hl.lift hv hm).mono (by unfold accessGrade;rw [Nat.succ_mul];omega)

theorem piece (hl : Thin N h L) (hv : Thin N h V) (hm : Thin N h M) :
    Thin N (h+accessGrade d+2*d+11) (pieceSize d L V M) :=
  (hl.lifted hv hm).block (hv.mono (Nat.le_add_right ..))

theorem cover (hl : Thin N h L) (hv : Thin N h V) (hm : Thin N h M) :
    Thin N (h+accessGrade d+2*d+16) (coverSize d L V M) := by
  have ht := (hl.two.mul (hl.ends (d := d) hv hm)).inc
  have he := (hl.lifted (d := d) hv hm).mul (hl.piece (d := d) hv hm)
  exact (ht.mul he).mono (by omega)

theorem amount_bound (hd : Thin N h d) (hl : Thin N h L) (hv : Thin N h V) (hm : Thin N h M) :
    Thin N (h+accessGrade d+3*d+20) (amount d L V M) := by
  have ht : Thin N (h+accessGrade d+2*d+13) (pieceSize d L V M*V+1) :=
    ((hl.piece hv hm).mul hv).inc.mono (by omega)
  have he := (hd.mono (by omega : h ≤ h+accessGrade d+2*d+13)).minor ht
  exact (hd.mul he).mono (by omega)

end Thin
end VASS.Ordinary.Travel
