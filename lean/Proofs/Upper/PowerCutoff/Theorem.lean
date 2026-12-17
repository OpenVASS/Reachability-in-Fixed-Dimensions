import Proofs.Upper.PowerCutoff.Rays

namespace VASS.Ordinary.Travel.Pricing

open Linear Shorten

variable {d k i j n o p L B C D E M H R q r a b t u w x y z : ℕ}
    {S : Shorten.Setup} {A : Data}

theorem power_cutoff : PowerCutoff := by
  intro S d n C E M h
  let u := C+E+M+2
  let a := Degree.ray S.rows S.coeff E
  have hu : 2 ≤ u := by unfold u; omega
  have hp {z : ℕ} (hz : z ≤ C) : Degree u 1 z := Degree.atom hu (by unfold u; omega)
  have hm : Degree u 1 M := Degree.atom hu (by unfold u; omega)
  have he : Degree u 1 E := Degree.atom hu (by unfold u; omega)
  have hd : Degree u a (rayLimit n S.rows S.input M S.coeff E) :=
    Degree.limit (hp h.slots) (hp h.rows) (hp h.input) hm (hp h.coeff) he
  have hl : 5*a+36 ≤ (C+E+2)^16 :=
    Degree.degree_le (h.rows.trans (by omega)) (h.coeff.trans (by omega)) (by omega) (by omega)
  refine ⟨(hd.inc ((show a ≤ 5*a+36 by omega).trans hl)).le,?_⟩
  intro i hi
  exact ((Degree.test (hp h.slots) (hp h.input) hm he hd (hp (h.ends i hi))
    (hp h.large)).inc hl).le

end VASS.Ordinary.Travel.Pricing
