import Proofs.Upper.Transverse.Free

namespace VASS.Ordinary.Raw.Reward

open Transverse

theorem transverse_rule : TransverseRule := by
  intro d J π i j k l σ F L C hF h hd hc hi hj hz ha
  have hs := stride h.proper hc hz ha
  have hm := mixed hc hz hs hd
  have one (m : Fin d) (hf : Unfunded J F m) : Unfunded J 1 m :=
    ⟨hf.1,lt_of_le_of_lt (Nat.mul_le_mul_right _ hF) hf.2⟩
  have hi' := one i h.two.2.1
  have hj' := one j h.two.2.2.1
  by_contra! ht
  have hl : Unfunded J 1 l := ⟨hm,by simpa using ht⟩
  rcases lt_or_gt_of_ne hs with hneg|hpos
  · have ho : Opposite J.graph π i l L := by
      refine ⟨(-C.stride l).toNat,(C.direction k).toNat,C.fee l,by omega,
        by have := hc.pos;omega,by have := hc.stride l;omega,
        by have := hc.small k;omega,hc.fee l,?_⟩
      intro c hh
      rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg hc.pos.le,equation hc hz hh]
      ring
    exact hj (Selection.unique h.unrelated hj' hl h.proper h.opposite ho)
  · apply Selection.different (t := C.fee l) (m := (C.direction k).toNat)
      (n := (C.stride l).toNat) h.unrelated hi hl hi' h.proper (by have := hc.pos;omega)
        (by omega)
    intro c hh
    rw [Int.toNat_of_nonneg hc.pos.le,Int.toNat_of_nonneg hpos.le,equation hc hz hh]
    ring

end VASS.Ordinary.Raw.Reward
