import Statements.ThinStore
import Proofs.Upper.FrameStore.Drop
import Proofs.Upper.RunScan.Series

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Linear.Grouping

variable {d L B M U X : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {F Z W : Journey d} {H K : Space d} {J : Finset (Fin d)} {i : Fin d}
  {s t : Chain d}


def support (x : Config d) (w : List (Arc d)) (y : Config d) : Journey d :=
  ⟨w.dedup,w,x,y⟩

namespace Subpiece

theorem run (h : Subpiece F x w y) : Run F.graph x w y := by
  obtain ⟨_,_,_,_,hw,_⟩ := h
  exact hw

theorem sub (h : Subpiece F x w y) : (support x w y).graph ⊆ F.graph :=
  fun _ ha => h.run.subset (List.mem_dedup.mp ha)

theorem used (h : Subpiece F x w y) (hf : Used F L) : Used (support x w y) L :=
  ⟨(clamp_length (List.nodup_dedup w) h.sub).trans hf.length,
    fun _ ha => hf.updates _ (h.sub ha),
    h.run.restrict (fun _ ha => List.mem_dedup.mpr ha),.inl (fun _ ha => List.mem_dedup.mp ha)⟩

theorem framed (h : Subpiece F x w y) (hf : Framed F H L) :
    Framed (support x w y) H (L+L*L) := by
  have h' := hf.enlarge (Nat.le_add_right L (L*L))
  refine ⟨h.used h'.used,(cycleSpace_mono h.sub).trans hf.space,h'.small,?_⟩
  obtain ⟨u,v,he,hu,_,_⟩ := h
  exact hf.levels u (w++v) x (he.trans (List.append_assoc ..)) hu

theorem box (h : Subpiece F x w y) (hi : Limited F.graph x w i U) :
    Store.InBox w.dedup (Eliminate.unit i) U x w := by
  intro a b z he hr
  rw [Eliminate.read_unit,Int.natAbs_natCast]
  exact hi a b z he (hr.mono h.sub)

theorem represents {f : Row d} (h : Subpiece F x w y)
    (hz : StoredRoute Z (support x w y) f U L) :
    (visit Z).Represents F.graph x y := by
  refine ⟨hz.refines.first,hz.refines.last,?_,?_⟩
  · intro j hj
    have he : cycleSpace Z.graph ≤ cycleSpace F.graph :=
      (hz.space _ (cycleSpace_mono h.sub)).trans wall_le
    have hk : cycleRank Z.graph < j := (dim_le he).trans_lt hj
    rw [above,if_neg (not_le.mpr hk)]
  · intro a b k he
    obtain ⟨t,hr,ht⟩ := hz.refines.project a b k he
    exact ⟨t,hr.mono h.sub,ht⟩

end Subpiece

theorem idle (G : List (Arc d)) (x : Config d) :
    (Chain.bridge x.stock x.stock).Represents G x x := by
  refine ⟨rfl,rfl,fun _ _ => rfl,?_⟩
  intro a b k h
  have he : b = a := by
    funext i
    exact Int.ofNat_inj.mp (sub_eq_zero.mp ((h.2 i).trans (sub_self _)))
  subst b
  exact ⟨[],.nil _,Nat.zero_le _⟩

end VASS.Ordinary.Raw.Terminal
