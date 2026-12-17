import Proofs.Upper.PlanarPart.Readings
import Proofs.Upper.TimedSites.Dates

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping Linear.Selection

variable {d n L E X T M U B l p r b c N K s h : ℕ} {G w u v : List (Arc d)}
    {W F D : Finset (Fin d)} {x y z : Config d} {A : Chunk d}
    {H : Space d} {t us vs : List (Site d)} {Y : Site d} {i : Fin d}
    {m : Fin n → Stock d} {a : Fin n → ℝ} {α : Stock d}

namespace StockPath

theorem contactBound {I : Type} {P : Bounds.Family I} {D : I → ℕ} (hd : Bounds.Within P D) :
    Bounds.Within P (fun x => contactCost (D x)) :=
  (((Bounds.Within.const 3).mul ((Bounds.Within.const 3).pow hd)).add (.const 1)).pow
    (hd.add (.const 1))

def labelCount (d L X : ℕ) := storedSize d L X + 1

theorem budget :
    ∃ c, ∀ d L X, d ≤ L → routeCap d L X ≤ elementary c (L+X) ∧
      contactCost d * leafSize d (labelCount d L X) ≤ elementary c (L+X) := by
  open Framed in
    let x (p : Data) := p.L+p.B
    have e := elementary_start x
    have hl : Bounds.Within (elementaryFamily x) Data.L := e.lower fun _ => Nat.le_add_right ..
    have hs : Bounds.Within (elementaryFamily x) Data.B := e.lower fun _ => Nat.le_add_left ..
    have hd : Bounds.Within (elementaryFamily x) Data.d := hl.lower Data.h
    have hv := (Placed.storeBound hd hl hs).add (.const 1)
    have hf := (((hd.mul hv).add (.const 1)).mul ((Bounds.Within.const 2).mul hd)).add (.const 1)
    obtain ⟨c,hc⟩ := (Placed.siteBound hd hl hs).add ((contactBound hd).mul hf)
    refine ⟨c,fun d L X h => ?_⟩
    have h' := hc ⟨d,L,X,h⟩
    exact ⟨((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans h',
      (Nat.le_add_left ..).trans h'⟩

theorem visits {cs : List (List (Arc d))} (h : Closing G A.waiting A.start A.word cs M L)
    (hw : Run G A.start A.word A.finish) (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hB : ∀ X, routeCap d L X ≤ elementary c (L+X)) :
    Labels A.waiting h.moves (peak A) (labelCount d L)
      (fun X => available G A (elementary c (L+X))) := by
  have hL (X) : L ≤ elementary c (L+X) :=
    (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans (hB X))
  refine ⟨peak_mono A,fun _ _ h' => Nat.succ_le_succ (stored_mono h'),?_,?_,?_⟩
  · rintro X T X' T' k v hx ht ⟨Y,hY,rfl⟩
    exact ⟨Y,{hY with
      ready := hY.ready.increase (elementary_mono c (Nat.add_le_add_left hx _))
      hit := fun _ e => (hY.hit _ e).mono ht},rfl⟩
  · intro X T k a ha
    obtain ⟨z,w,hz,hr,he⟩ := h.options k
    refine ⟨_,⟨(Timed.ready hr hl hv a ha).increase (hL X), List.Subset.refl _,rfl,
      ⟨_,hz,rfl,rfl⟩,?_⟩,congrArg (a • ·) he⟩
    simp
  intro F hf r hr X hx
  obtain ⟨τ,hτ⟩ := stored_labels _ _ _ _ _ _ _ _ _ _ _ _ hw h hl hv hf hr (small_peak hx)
  refine ⟨τ,fun u v huv hr' e T ht a ha θ hθ => ?_⟩
  obtain ⟨z,hz,hc⟩ := hτ u v huv hr' e
  have hd : visitCap d (storedSize d L X) L ≤ elementary c (L+X) :=
    (Nat.le_add_left ..).trans (hB X)
  have hb := ((chord_conic (m := h.moves) huv hc ha).scale hθ.le)
  refine ⟨⟨G,A.waiting,z.pc,marking z,_,F⟩,⟨?_,List.Subset.refl _,rfl,⟨_,hz,rfl,rfl⟩,?_⟩,rfl⟩
  · refine ⟨hl.trans (hL X),fun _ e i => (hv _ e i).trans (hL X),
      fun _ _ => Int.natCast_nonneg _,.inr ⟨hf,Committed.enlarge hb hd⟩⟩
  · exact fun _ h' => hit_peak hw (ht _ h')

end StockPath
end VASS.Ordinary.Raw.Terminal
