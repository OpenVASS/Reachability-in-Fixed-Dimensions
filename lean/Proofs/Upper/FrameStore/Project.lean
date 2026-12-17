import Statements.FrameStore
import Proofs.Upper.Reported.Product
import Proofs.Upper.SplitVisit.Theorem
import Proofs.Upper.Components.Embed
import Proofs.Upper.GroupProduct.Install

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping

variable {d l r n b s p q L M E B D X N : ℕ} {G w u v : List (Arc d)}
  {F Z W : Journey d} {f : Row d} {J : Finset (Fin d)} {H : Space d}


theorem Used.enlarge (h : Used F L) (hl : L ≤ M) : Used F M :=
  ⟨h.length.trans hl,fun _ ha i => (h.updates _ ha i).trans hl,h.run,h.coverage⟩

theorem Used.of_ready (h : Chain.Ready L (.visit F)) : Used F L :=
  ⟨h.1,h.2.1,h.2.2.2.1,.inl h.2.2.2.2⟩

theorem Refines.refl (F : Journey d) : Refines F F :=
  ⟨rfl,rfl,rfl,fun _ _ _ h => h⟩

theorem Refines.trans (h : Refines Z F) (g : Refines F W) : Refines Z W :=
  ⟨h.first.trans g.first,h.last.trans g.last,h.changes.trans g.changes,
    fun _ _ _ e => g.project _ _ _ (h.project _ _ _ e)⟩

theorem Framed.enlarge (h : Framed F H L) (hl : L ≤ M) : Framed F H M := by
  refine ⟨h.used.enlarge hl,h.space,?_,?_⟩
  · obtain ⟨a,ha,he⟩ := h.small
    exact ⟨a,fun f hf i => (ha f hf i).trans hl,he⟩
  · obtain ⟨r,hr,he⟩ := h.level
    exact ⟨r,fun i => (hr i).trans (by exact_mod_cast hl),he⟩

namespace StoredRoute

open Store Journey

theorem lower (hg : G ⊆ product F.graph f B) (he : cycleSpace F.graph ≤ H) :
    cycleSpace G ≤ wall H f := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,⟨⟨p,hp⟩,_⟩,rfl⟩
  have hv := he (closed_space (project_walk hg hp))
  rw [projection] at hv
  have hz : charge f (effect u) = 0 := cycle_zero hg hp
  exact mem_wall.mpr ⟨hv,by rw [evaluate_lift,hz,Int.cast_zero]⟩

theorem projects (hg : G ⊆ product F.graph f B)
    (he : w.map (project B) = F.word) (hx : (read f F.start.stock).natAbs ≤ B)
    (hy : (read f F.finish.stock).natAbs ≤ B) :
    Refines ⟨G,w,liftConfig f B F.start,liftConfig f B F.finish⟩ F := by
  refine ⟨rfl,rfl,?_,?_⟩
  · change Travel.changes w = _
    rw [← he,Travel.changes,Travel.changes,List.map_map]
    rfl
  rintro x y n ⟨u,hr,hn⟩
  have ht : Run F.graph (forget B (atStock (packAt B F.start (read f F.start.stock)) x))
      (u.map (project B)) (forget B (atStock (packAt B F.finish (read f F.finish.stock)) y)) :=
    MultiStore.down_run (G := F.graph) (fs := [f]) (B := B) hg hr
  rw [forget_at hx,forget_at hy] at ht
  exact ⟨_,ht,by rw [List.length_map];exact hn⟩

end StoredRoute
end VASS.Ordinary.Raw.Terminal
