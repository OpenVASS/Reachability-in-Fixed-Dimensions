import Proofs.Upper.FrameStore.Face
import Proofs.Upper.Axes.Budget

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping

variable {d l r n b s p q L M E B D X N : ℕ} {G w u v : List (Arc d)}
  {F Z W : Journey d} {f : Row d} {J : Finset (Fin d)} {H : Space d}


namespace Framed

section

variable {I : Type} {P : Bounds.Family I} {a b t e m u : I → ℕ}

theorem frame_bound (ha : Bounds.Within P a) (hb : Bounds.Within P b) (ht : Bounds.Within P t) :
    Bounds.Within P (fun i => frameSize (a i) (b i) (t i)) := by
  have hwidth := ((Bounds.Within.const 2).mul ht).add (.const 1)
  have hg := (Bounds.Within.const 2).mul ((ha.mul (hb.mul hb)).mul hb)
  have hr := hb.add ((ht.add ((ha.mul hb).mul hb)).mul hb)
  exact ((hb.mul hwidth).add hg).add hr

theorem box_bound (ha : Bounds.Within P a) (hm : Bounds.Within P m) (ht : Bounds.Within P t) :
    Bounds.Within P (fun i => box (a i) (m i) (t i)) :=
  (((Bounds.Within.const 2).mul ((ha.add (.const 1)).mul ht)).add (.const 1)).pow hm

theorem face_bound (ha : Bounds.Within P a) (hm : Bounds.Within P m)
    (ht : Bounds.Within P t) (he : Bounds.Within P e) (hu : Bounds.Within P u) :
    Bounds.Within P (fun i => faceSize (a i) (m i) (t i) (e i) (u i)) := by
  have h := ha.add ((Bounds.Within.const 2).mul hm)
  have hb := ((ha.mul ht).mul he).mul (hm.mul (h.mul (box_bound h hm ht)))
  exact hb.add ((ha.mul (box_bound ha hm ht)).mul (hu.add (ha.mul (hu.mul hb))))

end

def afterOne (d L B : ℕ) := frameSize d (L+B) B + 1
def afterTwo (d L B : ℕ) := frameSize d (afterOne d L B) (nextBox d L B)

structure Data where
  d : ℕ
  L : ℕ
  B : ℕ
  h : d ≤ L

theorem budget : ∃ c, ∀ d L B, d ≤ L →
    afterOne d L B + afterTwo d L B ≤ elementary c (L+B) := by
  let x (p : Data) := p.L+p.B
  have h := elementary_start x
  have hl : Bounds.Within (elementaryFamily x) Data.L := h.lower fun _ => Nat.le_add_right ..
  have hb : Bounds.Within (elementaryFamily x) Data.B := h.lower fun _ => Nat.le_add_left ..
  have hd : Bounds.Within (elementaryFamily x) Data.d := hl.lower Data.h
  have hm := ((hd.add (.const 1)).mul (hl.add (.const 1))).pow hd
  have ho := (frame_bound hd h hb).add (.const 1)
  have hq := face_bound hd hd hm (hl.add (hl.mul hl)) hb
  obtain ⟨c,hc⟩ := ho.add (frame_bound hd ho hq)
  exact ⟨c,fun d L B hd => hc ⟨d,L,B,hd⟩⟩

end Framed
end VASS.Ordinary.Raw.Terminal
