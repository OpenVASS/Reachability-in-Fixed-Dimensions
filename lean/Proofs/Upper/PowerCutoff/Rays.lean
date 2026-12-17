import Proofs.Upper.PowerCutoff.Degree

namespace VASS.Ordinary.Travel.Pricing

open Linear Shorten

variable {d k i j n o p L B C D E M H R q r a b t u w x y z : ℕ}
    {S : Shorten.Setup} {A : Data}

namespace Degree

def ray (o B E : ℕ) := (18 + 12*o) * Shorten.limit B E + 12*o

theorem limit (hn : Degree u 1 n) (ho : Degree u 1 o) (hl : Degree u 1 L)
    (hm : Degree u 1 M) (hc : Degree u 1 B) (he : Degree u 1 E) :
    Degree u (ray o B E) (rayLimit n o L M B E) := by
  have hi := one hn.base
  have ht := two hn.base
  have hr : Degree u (12*o) (rayCount n o L M) := (hn.add ho).box ((hm.mul hl).add hi)
  have hN := hn.mul (hr.mul hm)
  have hJ := hi.add (hn.mul (hi.add (hm.add (hm.mul hl))))
  have hq := (((ht.mul he).mul hc).mul (hJ.add (hc.mul hN))).add hi
  have hd := (hq.pow (le_refl (Shorten.limit B E))).mul hr
  exact hd.inc (by unfold ray; apply Nat.add_le_add_right; apply Nat.mul_le_mul_right; omega)

theorem test (hn : Degree u 1 n) (hl : Degree u 1 L) (hm : Degree u 1 M)
    (he : Degree u 1 E) (hd : Degree u a D)
    (ht : Degree u 1 (2*endSize d L L H+1)) (hu : Degree u 1 4) :
    Degree u (5*a+36) (testPower d L H (D*M) (4*weight n E) D) := by
  have hi := one hn.base
  have hr := hu.mul ((hn.add hi).mul he)
  have hT := hd.mul hm
  have hk := ((hl.mul ((ht.mul hT).add ((ht.mul hr).mul hT))).add hi).mul ht
  exact (((hk.add hi).add (hk.mul hr)).mul hd).inc (by omega)

theorem degree_le (ho : o ≤ q) (hc : B ≤ q) (he : E ≤ q) (hq : 2 ≤ q) :
    5*ray o B E+36 ≤ q^16 := by
  calc
    _ ≤ 5*ray q q q+36 := by unfold ray Shorten.limit; gcongr
    _ ≤ q^4*2^12 := by
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hq
      unfold ray Shorten.limit
      ring_nf
      omega
    _ ≤ q^4*q^12 := by gcongr
    _ = _ := by rw [← pow_add]

end Degree

end VASS.Ordinary.Travel.Pricing
