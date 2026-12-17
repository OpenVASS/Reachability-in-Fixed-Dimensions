import Proofs.Upper.Pointed.Price
import Proofs.Upper.LineBound.Scale
import Proofs.Upper.Strip.Theorem

namespace VASS.Ordinary.Raw.Bits

open Plane

variable {f g : Input → ℕ}

theorem Wide.graph (h : Wide f) : Wide (fun x => graphSize (f x)) := by
  have hk := h.add ((h.mul (h.mul h)).mul h)
  exact h.add (h.mul (((Wide.const 2).mul hk).add (.const 1)))

theorem Wide.corner_size (h : Wide f) (ht : Wide g) :
    Wide (fun x => cornerCost (f x) (g x)) := by
  have hl := h.mul h
  have hk := ht.add hl
  have ha := hk.mul hk
  have hh := (ha.add ha).mul hl
  have hc := (hh.add hh).add hl
  have hp := h.mul (h.mul hl)
  exact (h.mul (((h.mul (h.mul hc)).add hp).add hp)).add hl

end VASS.Ordinary.Raw.Bits

namespace VASS.Ordinary.Raw.Plane

open Bits

theorem pointed_size : ∃ b c, ∀ d B : ℕ, 6 ≤ B → d ≤ B →
    let L := 2^B
    let N := B^b+B
    Line.dataSize (Line.lineSize (graphSize (L+L))) ≤ 2^N ∧
      cornerCost L (L+L) ≤ 2^N ∧ (2*(d*d)+1)*N ≤ B^c := by
  have h := Small.bits.exp
  have hg := (h.add h).graph.line.data
  obtain ⟨b,hb⟩ := (hg.add (h.corner_size (h.add h))).bound
  have ht := Small.dim.mul Small.dim
  obtain ⟨c,hc⟩ := (((Small.const 2).mul ht).add (.const 1)).mul ((Small.power b).add Small.bits)
  refine ⟨b,c,?_⟩
  intro d B hB hd L N
  let x : Input := ⟨B,d,hB,hd⟩
  have he : Line.dataSize (Line.lineSize (graphSize (L+L))) + cornerCost L (L+L) ≤ 2^N :=
    (hb x).trans (Chain.Gap.exp_mono (Nat.le_add_right ..))
  exact ⟨by omega,by omega,hc x⟩

end VASS.Ordinary.Raw.Plane
