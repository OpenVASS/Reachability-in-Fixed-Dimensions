import Proofs.Upper.OuterCost.Price
import Proofs.Upper.FrameStore.Cost

/-! A uniform bound for both stores used in the middle chain. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Linear Linear.Ordered Linear.Grouping

variable {α : Type} {F : Bounds.Family α} {d l L P M R E B U : α → ℕ}

theorem minor_bound (hd : Bounds.Within F d) (hp : Bounds.Within F P) :
    Bounds.Within F (fun x => minorSize (d x) (P x)) :=
  ((hd.add (.const 1)).mul (hp.add (.const 1))).pow hd

theorem capacity_bound (hd : Bounds.Within F d) (hp : Bounds.Within F P)
    (hu : Bounds.Within F U) (hb : Bounds.Within F B) :
    Bounds.Within F (fun x => Journey.capacity (d x) (P x) (U x) (B x)) := by
  have hf := Framed.face_bound hd hd (minor_bound hd hp) hu hb
  exact (hb.add hf).lower fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..)

theorem reading_bound (hd : Bounds.Within F d) (hp : Bounds.Within F P)
    (hu : Bounds.Within F U) (hb : Bounds.Within F B) :
    Bounds.Within F (fun x => radius (d x) (P x) (U x) (B x)) := by
  have v := hp.mul hp
  have m := minor_bound hd v
  exact ((hd.mul m).mul hu).add
    ((hd.mul (m.mul v)).mul (hb.add ((hd.mul hb).mul hu)))

theorem cost_bound (hd : Bounds.Within F d) (hl : Bounds.Within F L)
    (hp : Bounds.Within F P) (hu : Bounds.Within F U) (hb : Bounds.Within F B) :
    Bounds.Within F (fun x => cost (d x) (L x) (P x) (U x) (B x)) := by
  have w := width_bound (capacity_bound hd (hp.mul hp) hu hb)
  have v := (hl.add hu).add (minor_bound hd (hp.mul hp))
  exact (hp.add (hp.mul (w.pow hd))).add
    (Framed.frame_bound hd v (reading_bound hd hp hu hb))

end VASS.Ordinary.Raw.Terminal.Outer
