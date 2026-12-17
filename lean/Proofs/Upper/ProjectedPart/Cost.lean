import Proofs.Upper.ProjectedPart.Join

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

namespace Placed

section

variable {I : Type} {P : Bounds.Family I} {D L T U : I → ℕ}

theorem chunkBound (hd : Bounds.Within P D) (ht : Bounds.Within P T) :
    Bounds.Within P (fun i => chunkSize (D i) (T i)) := by
  have hk := (((Bounds.Within.const 2).mul ht).add (.const 1)).pow hd
  exact hk.mul (Framed.box_bound hk hd ht)

theorem storeBound (hd : Bounds.Within P D) (hl : Bounds.Within P L)
    (ht : Bounds.Within P T) :
    Bounds.Within P (fun i => storedSize (D i) (L i) (T i)) :=
  hl.mul ((((Bounds.Within.const 2).mul ht).add (.const 1)).pow hd)

theorem siteBound (hd : Bounds.Within P D) (hl : Bounds.Within P L)
    (ht : Bounds.Within P T) :
    Bounds.Within P (fun i => routeCap (D i) (L i) (T i) +
      (D i+1)*(storedSize (D i) (L i) (T i)+1)) := by
  have hg := storeBound hd hl ht
  have hb := (chunkBound hd (hg.mul hl)).mul hg
  have hv := hb.add (hg.mul (((Bounds.Within.const 2).mul hg).add (.const 1)))
  exact ((hl.add (hg.add (.const 1))).add hv).add ((hd.add (.const 1)).mul (hg.add (.const 1)))

theorem costBound (hd : Bounds.Within P D) (hl : Bounds.Within P L)
    (ht : Bounds.Within P T) (hu : Bounds.Within P U) :
    Bounds.Within P (fun i => (D i+1)*routeError (D i) (L i) (T i) (U i)) := by
  have hg := storeBound hd hl ht
  have hc := chunkBound hd ((hu.add (hg.mul hl)).add (hg.mul hl))
  have hr := hg.add (hc.mul hg)
  exact (hd.add (.const 1)).mul ((hg.add (.const 1)).mul ((hr.mul hl).add hl))

end

structure Data where
  dim : ℕ
  size : ℕ
  low : ℕ
  high : ℕ
  le : dim ≤ size

theorem budget (c : ℕ) :
    ∃ a b, ∀ d L s U, d ≤ L →
      let T := (1+s) * elementary c (d+L+L)
      routeCap d L T + (d+1)*(storedSize d L T+1) ≤ elementary a (L+s) ∧
      (d+1)*routeError d L T U ≤ elementary b (L+s+U) := by
  let m (x : Data) := x.size+x.low
  let n (x : Data) := m x+x.high
  have h (f : Data → ℕ) (hf : ∀ x, m x ≤ f x) := by
    have e := elementary_start f
    have hl : Bounds.Within (elementaryFamily f) Data.size :=
      e.lower fun x => (Nat.le_add_right ..).trans (hf x)
    have hd : Bounds.Within (elementaryFamily f) Data.dim := hl.lower fun x => x.le
    have hs : Bounds.Within (elementaryFamily f) Data.low :=
      e.lower fun x => (Nat.le_add_left ..).trans (hf x)
    have ht := ((Bounds.Within.const 1).add hs).mul (((hd.add hl).add hl).elementary c)
    exact And.intro hd (And.intro hl ht)
  obtain ⟨hd,hl,ht⟩ := h m (fun _ => le_rfl)
  obtain ⟨a,ha⟩ := siteBound hd hl ht
  obtain ⟨hd',hl',ht'⟩ := h n (fun _ => Nat.le_add_right ..)
  have hu : Bounds.Within (elementaryFamily n) Data.high :=
    (elementary_start n).lower fun _ => Nat.le_add_left ..
  obtain ⟨b,hb⟩ := costBound hd' hl' ht' hu
  exact ⟨a,b,fun d L s U hd => ⟨ha ⟨d,L,s,U,hd⟩,hb ⟨d,L,s,U,hd⟩⟩⟩

end Placed
end VASS.Ordinary.Raw.Terminal
