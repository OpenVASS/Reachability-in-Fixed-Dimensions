import Statements.OuterCost
import Proofs.Upper.TerminalScale.Cost

/-! Keep the visit count, error and local graph bound as separate
arguments of the report and product estimates. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Linear Linear.Ordered Linear.Grouping

variable {α : Type} {F : Bounds.Family α} {d l L P M R E B U : α → ℕ}

theorem report_bound (hd : Bounds.Within F d) (hl : Bounds.Within F l)
    (hm : Bounds.Within F M) (hr : Bounds.Within F R) (he : Bounds.Within F E) :
    Bounds.Within F (fun x => Panel.limit (d x) (l x) (M x) (R x) (E x)) := by
  have a := (Bounds.Within.const 2).mul hm.volume
  have y := a.dual_bound a a hm.matrix
  have w := (Bounds.Within.const 2).pow hm
  have e := ((Bounds.Within.const 2).pow (hr.add hm.panel)).add ((he.add (w.mul w)).add he)
  exact (((a.add a).mul y).mul e).add ((a.mul y).mul
    (e.add (((hl.add (.const 1)).mul (hd.mul hm.matrix)).mul e)))

theorem price_bound (hd : Bounds.Within F d) (hl : Bounds.Within F l)
    (hm : Bounds.Within F M) (hr : Bounds.Within F R) (he : Bounds.Within F E)
    (hp : Bounds.Within F P) :
    Bounds.Within F (fun x => price (d x) (l x) (M x) (R x) (E x) (P x)) := by
  have w := (Bounds.Within.const 2).pow hm
  have q := report_bound hd hl hm hr he
  have n := hm.rate_limit
  exact n.add (((q.add (hd.mul (n.mul he))).add q).add
    ((Bounds.Within.const 2).mul (hp.mul (hd.mul (n.mul w)))))

theorem width_bound (hb : Bounds.Within F B) :
    Bounds.Within F (fun x => Store.width (B x)) :=
  ((Bounds.Within.const 2).mul hb).add (.const 1)

theorem product_bound (hd : Bounds.Within F d) (hl : Bounds.Within F l)
    (hm : Bounds.Within F M) (hr : Bounds.Within F R) (he : Bounds.Within F E)
    (hp : Bounds.Within F P) :
    Bounds.Within F (fun x => productCost (d x) (l x) (M x) (R x) (E x) (P x)) := by
  have w := (Bounds.Within.const 2).pow hm
  exact w.add (w.mul (width_bound (price_bound hd hl hm hr he hp)))

end VASS.Ordinary.Raw.Terminal.Outer
