import Proofs.Upper.TerminalScale.Linear
import Proofs.Upper.Abundance.Growth

namespace VASS.Bounds.Within

open Ordinary Ordinary.Raw.Terminal Linear Linear.Ordered

variable {α : Type} {F : Bounds.Family α} {g h : α → ℕ}

theorem panel (hm : Within F g) : Within F (fun x => Panel.room (g x)) :=
  (Within.const 8).mul ((((hm.add (.const 1)).pow (.const 2)).add (.const 1)).pow (.const 3))

theorem volume (hm : Within F g) : Within F (fun x => Lineup.volume (g x)) :=
  (Within.const 32).mul (hm.panel.pow (.const 3))

theorem matrix (hm : Within F g) : Within F (fun x => Assembly.coeff (Panel.room (g x))) :=
  (((Within.const 2).mul hm.panel).add (.const 1)).mul ((Within.const 2).pow hm.panel)

theorem mark_limit (hm : Within F g) (hr : Within F h) :
    Within F (fun x => Lineup.markLimit (g x) (h x)) :=
  (hm.volume.mul (hm.volume.dual_bound hm.volume hm.volume hm.matrix)).mul
    ((Within.const 2).pow (hr.add hm.panel))

theorem rate_limit (hm : Within F g) : Within F (fun x => Lineup.priceLimit (g x)) := by
  have a := (Within.const 2).mul hm.volume
  exact a.mul ((a.dual_bound a a hm.matrix).mul hm.matrix)

theorem price_limit (hm : Within F g) (hr : Within F h) :
    Within F (fun x => Panel.limit (g x) (g x) (g x) (h x) 1) := by
  have a := (Within.const 2).mul hm.volume
  have y := a.dual_bound a a hm.matrix
  have w := (Within.const 2).pow hm
  have e := ((Within.const 2).pow (hr.add hm.panel)).add
    (((Within.const 1).add (w.mul w)).add (.const 1))
  exact (((a.add a).mul y).mul e).add ((a.mul y).mul
    (e.add (((hm.add (.const 1)).mul (hm.mul hm.matrix)).mul e)))

theorem storage_limit (hm : Within F g) (hr : Within F h) :
    Within F (fun x => Panel.boxSize (g x) (g x) (g x) (h x) 1 (2^g x)) := by
  have w := (Within.const 2).pow hm
  have q := hm.price_limit hr
  have n := hm.rate_limit
  exact ((q.add (hm.mul (n.mul (.const 1)))).add q).add
    ((Within.const 2).mul (w.mul (hm.mul (n.mul w))))

theorem resource_bound {A : α → Resources}
    (hm : Within F fun x => (A x).M) (hr : Within F fun x => (A x).R)
    (hw : Within F fun x => (A x).W) (hs : Within F fun x => (A x).S)
    (hq : Within F fun x => (A x).Q) (ht : Within F fun x => (A x).T)
    (hn : Within F fun x => (A x).N) : Within F fun x => (A x).total := by
  have he := (((((hm.add hr).add hw).add hs).add hq).add ht).add hn
  have n := (hs.pow (.const 150)).add (.const 1)
  have a := (n.add hm).pow ((Within.const 2).pow (n.pow hw))
  have b := ((hn.mul hm).add (ht.mul (hs.pow (.const 145)))).mul (hm.add (.const 1))
  exact (((((he.add a).add (hm.mark_limit hr)).add hm.rate_limit).add b).add
    (hm.price_limit hr)).add (hm.storage_limit hr)

end VASS.Bounds.Within
