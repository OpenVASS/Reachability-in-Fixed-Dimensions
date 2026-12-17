import Proofs.Upper.NativeGrowth.Grade

namespace VASS.Ordinary.Travel

variable {N h k e a b c d L V M n m X : ℕ}

namespace Thin

theorem short (hl : Thin N h L) (hv : Thin N h V) (ha : Thin N h a) :
    Thin N (h + shortPower d + 6) (shortSize d L V a) := by
  have h₃ := hl.two.inc
  exact (((((hl.two.mul hl).add hv).add ha).add h₃).raise (shortPower d)).mono (by omega)

theorem store (hl : Thin N h L) (ha : Thin N h a) :
    Thin N (h+d+4) (storedSize d L a) :=
  (hl.mul (((ha.two.mul ha).inc).raise d)).mono (by omega)

theorem minor (hd : Thin N h d) (hm : Thin N h M) :
    Thin N (h+d+3) (Linear.minorSize d M) :=
  ((hd.inc.mul hm.inc).raise d).mono (by omega)

theorem chunk (hm : Thin N h M) :
    Thin N (h+2*d+8) (Linear.chunkSize d M) := by
  have hk := (hm.two.mul hm).inc.raise d
  have hb := (hm.two.mul (hk.inc.mul hm)).inc.raise d
  exact (hk.mul hb).mono (by omega)

theorem block (hl : Thin N h L) (hv : Thin N h V) :
    Thin N (h+2*d+11) (blockSize d L V) := by
  have hm : Thin N (h+1) (L*V) := (hl.mul hv).mono (by omega)
  exact ((hm.chunk (d := d)).mul hl).mono (by omega)

theorem price (hd : Thin N h d) (hl : Thin N h L) (hv : Thin N h V) :
    Thin N (h+3*d+15) (priceSize d L V) := by
  have hm := ((hl.block (d := d) hv).mul hv).mono
    (show _ ≤ h+2*d+12 by omega)
  exact (hd.mono (by omega : h ≤ h+2*d+12)).minor hm |>.mono (by omega)

end Thin
end VASS.Ordinary.Travel
