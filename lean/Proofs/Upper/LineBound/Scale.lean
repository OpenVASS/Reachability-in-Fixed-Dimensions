import Statements.LineBound
import Proofs.Upper.LineBound.Bits
import Proofs.Upper.LineBound.Open
import Proofs.Upper.Base.Power

namespace VASS.Ordinary.Raw.Bits

open Plane
variable {f g : Input → ℕ}

theorem Wide.track (h : Wide f) : Wide (fun x => trackSize (f x)) :=
  ((h.add (.const 1)).mul (h.add (.const 1))).add h

theorem Wide.chunk (h : Wide f) :
    Wide (fun x => Linear.chunkSize x.dim (f x)) := by
  have hk := (((Wide.const 2).mul h).add (.const 1)).pow Small.dim
  exact hk.mul ((((Wide.const 2).mul ((hk.add (.const 1)).mul h)).add (.const 1)).pow Small.dim)

theorem Wide.major_size (h : Wide f) : Wide (fun x => major (f x)) := by
  have h₂ := h.mul h
  have h₄ := h₂.mul h₂
  have hr := h₄.add h₄
  have ht := hr.add (.const 1)
  have hs := ht.add hr
  have hw := (hr.mul h).add (((hs.add hs).add (ht.mul h)).mul h)
  exact ((((Wide.const 1).add h₂).add ((h₂.mul h).mul h)).add ht).add hw

theorem Wide.data (h : Wide f) : Wide (fun x => Line.dataSize (f x)) :=
  let h₂ := (Wide.const 2).mul h
  ((Wide.const 1).add h₂).add (h₂.mul h)

theorem Wide.line (h : Wide f) : Wide (fun x => Line.lineSize (f x)) := by
  have h₂ := Wide.const 2
  have hm := h.mul h
  have h₁ := h.add (.const 1)
  have hf := ((h₁.mul h₁).add ((((h₂.mul hm).add (.const 1)).mul hm).mul h)).add h
  have hs := h.mul (h.mul (h.mul hf))
  exact (hs.add hf).add hs

theorem Small.support (h : Small f) :
    Small (fun x => supportBound x.dim (f x)) :=
  ((((h.add (.const 2)).mul Small.dim).add h).add (.const 2)).mul Small.dim

theorem Wide.span_cost (h : Wide f) (hn : Small g) :
    Wide (fun x => spanCost x.dim (f x) (g x)) := by
  have h₂ := h.mul h
  have hc := ((h₂.mul h).add h₂).add (h.add (.const 1))
  exact ((h₂.add h).add h).add (hn.support.wide.mul hc)

end VASS.Ordinary.Raw.Bits
