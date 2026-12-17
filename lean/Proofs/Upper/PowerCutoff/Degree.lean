import Statements.PowerCutoff
import Proofs.Upper.PricePlan.Theorem

namespace VASS.Ordinary.Travel.Pricing

open Linear Shorten

variable {d k i j n o p L B C D E M H R q r a b t u w x y z : ℕ}
    {S : Shorten.Setup} {A : Data}

structure Degree (u a x : ℕ) : Prop where
  base : 2 ≤ u
  le : x ≤ u^a

namespace Degree

theorem atom (hu : 2 ≤ u) (h : x ≤ u) : Degree u 1 x :=
  ⟨hu,by simpa using h⟩

theorem inc (h : Degree u a x) (ha : a ≤ b) : Degree u b x :=
  ⟨h.base,h.le.trans (Nat.pow_le_pow_right (by have := h.base; omega) ha)⟩

theorem mul (h : Degree u a x) (h' : Degree u b y) : Degree u (a+b) (x*y) :=
  ⟨h.base,by rw [pow_add]; exact Nat.mul_le_mul h.le h'.le⟩

theorem add (h : Degree u a x) (h' : Degree u b y) : Degree u (a+b+1) (x+y) := by
  refine ⟨h.base,?_⟩
  rw [pow_succ]
  exact (Nat.add_le_add (h.inc (Nat.le_add_right a b)).le (h'.inc (Nat.le_add_left b a)).le).trans
    (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ h.base)

theorem pow (h : Degree u a x) (hb : y ≤ b) : Degree u (a*b) (x^y) := by
  refine ⟨h.base,?_⟩
  rw [pow_mul]
  exact (Nat.pow_le_pow_left h.le _).trans
    (Nat.pow_le_pow_right (by have := h.base; positivity) hb)

theorem one (hu : 2 ≤ u) : Degree u 1 1 := atom hu (by omega)

theorem two (hu : 2 ≤ u) : Degree u 1 2 := atom hu hu

theorem box (hd : Degree u a d) (hl : Degree u b L) :
    Degree u ((1+(a+1+1+b)+1+1)*o) (Linear.box d o L) :=
  let h := one hd.base
  (((two hd.base).mul ((hd.add h).mul hl)).add h).pow le_rfl

end Degree

end VASS.Ordinary.Travel.Pricing
