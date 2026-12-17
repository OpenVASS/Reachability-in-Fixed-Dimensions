import Proofs.Upper.FrameStore.Cost

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping

variable {d l r n b s p q L M E B D X N : ℕ} {G w u v : List (Arc d)}
  {F Z W : Journey d} {f : Row d} {J : Finset (Fin d)} {H : Space d}


open Framed

theorem frame_drop : FrameDrop := by
  obtain ⟨a,ha⟩ := Framed.budget
  refine ⟨a,?_⟩
  intro d F H f L B hd hF hp hf hb hsg hbox
  have h₁ : afterOne d L B ≤ elementary a (L+B) :=
    (Nat.le_add_right ..).trans (ha d L B hd)
  have h₂ : afterTwo d L B ≤ elementary a (L+B) :=
    (Nat.le_add_left ..).trans (ha d L B hd)
  have hF' := hF.enlarge (Nat.le_add_right L B)
  obtain ⟨Z,hz,hz'⟩ := frame_store _ _ _ _ hF'.used hbox
  have hZ : Framed Z (wall H f) (afterOne d L B) :=
    (hz' _ hF' hf (fun i => (hb i).trans (Nat.le_add_left ..))).enlarge (Nat.le_succ _)
  by_cases h : Positive (wall H f)
  · exact ⟨Z,_,hz.refines,hZ.enlarge h₁,wall_le,
      .inl ⟨hf.dimension_eq,h,hz.localBound hF.used hsg⟩⟩
  obtain ⟨i,hi,hl⟩ := hF.second hp h hb hbox
  have hi' : PriceBound (Eliminate.unit i) (afterOne d L B) :=
    fun j => Visits.unit_fit i j (Nat.succ_pos _)
  obtain ⟨W,hw,hw'⟩ := frame_store _ _ _ _ hZ.used (hz.limited hbox.start hl)
  refine ⟨W,_,hw.refines.trans hz.refines,(hw' _ hZ hi hi').enlarge h₂,
    wall_le.trans wall_le,.inr ?_⟩
  exact (congrArg Nat.succ hi.dimension_eq).trans hf.dimension_eq

end VASS.Ordinary.Raw.Terminal
