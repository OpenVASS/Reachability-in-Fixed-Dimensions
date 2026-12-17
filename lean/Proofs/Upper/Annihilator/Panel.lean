import Proofs.Upper.Annihilator.Room
import Proofs.Upper.Unscanned.Input
import Proofs.Upper.Unscanned.Theorem
import Proofs.Upper.Side.Interval

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Finset

noncomputable section

variable {d l r D L B M S P R W Q T c p q : ℕ} {G : List (Arc d)} {J U : Finset (Fin d)}
  {A : Spine d l r} {x y u v : Stocking d} {f : ℕ → Row d} {E F : End d}

theorem Spine.Valid.enlarge (ha : A.Valid G J L) (h : L ≤ S) : A.Valid G J S where
  dim := ha.dim.trans h
  count := ha.count.trans h
  width := ha.width.trans h
  updates a e i := (ha.updates a e i).trans h
  minors n j a := (ha.minors n j a).trans h
  sub := ha.sub
  tours := ha.tours
  paths := ha.paths
  cycles := ha.cycles
  span := ha.span
  inactive := ha.inactive
  short k := ⟨(ha.short k).1.trans h,(ha.short k).2.1.trans h,
    fun j => ((ha.short k).2.2 j).trans h⟩

namespace Panel

variable {I : Panel d l r} {Z : Fin d → Row d}

abbrev Level (I : Panel d l r) (Z : Fin d → Row d) (M : ℕ) :=
  I.stem.Levels I.old.graph I.active Z I.potential I.period (2^M) (2^M)

theorem Ready.exterior {s t : List (Stage d)} (hi : I.Ready c M W S Q T)
    (hz : I.Level Z M) (hx : Allows M I.period I.left x) (hy : Allows M I.period I.right y)
    (hl : Spine.SameLevel Z I.left I.right x y)
    (hs : Stage.original s = I.ends.reference false) (ht : Stage.original t = I.ends.reference true) :
    I.stem.Exterior I.active I.potential I.period I.old.start.pc I.old.finish.pc x y s t := by
  exact hz.exterior _ _ I.left I.right I.old.word x y s t hi.run hi.base
    (by rw [hs,ht];exact hi.records) (fun i _ => hx.floor_left i) hx.2 hy.2 hl

variable {X Y : Type} {V : Visits X Empty Y d l r}

theorem Ready.correct (hi : I.Ready c M W S Q T) (h : 2^M ≤ S) (hv : V.active = I.active) :
    I.stem.Valid I.old.graph V.active S := by
  rw [hv]
  exact hi.valid.enlarge h

theorem weights (hv : V.column = I.stem.weighted I.period) :
    ∀ k j i, V.column k j i = (I.period : ℤ)*effect (I.stem.cycle k j) i := by
  rw [hv]
  exact fun _ _ _ => rfl

end Panel
end
end VASS.Ordinary.Raw.Terminal
