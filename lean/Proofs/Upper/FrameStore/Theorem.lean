import Proofs.Upper.FrameStore.Project

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping

variable {d l r n b s p q L M E B D X N : ℕ} {G w u v : List (Arc d)}
  {F Z W : Journey d} {f : Row d} {J : Finset (Fin d)} {H : Space d}


namespace StoredRoute

open Store Journey

theorem make (h : Used F L) (hb : InBox F.graph f B F.start F.word) :
    ∃ Z, StoredRoute Z F f B L := by
  obtain ⟨u,hu,he⟩ := Store.forward h.run hb
  have hg : u.dedup ⊆ product F.graph f B := fun _ ha => hu.subset (List.mem_dedup.mp ha)
  have hv : BoundUpdates u.dedup L := fun _ ha i => h.updates _ (edge_facts (hg ha)).1 i
  have hz := hb F.word [] F.finish (List.append_nil _).symm h.run
  refine ⟨_,projects hg he hb.start hz,hg,he,rfl,rfl,?_,hv,fun _ => lower hg,?_⟩
  · refine ⟨(clamp_length (List.nodup_dedup u) hg).trans
      ((length_bound ..).trans (Nat.mul_le_mul_right _ h.length)),?_,
      hu.restrict (by intro a ha;exact List.mem_dedup.mpr ha),.inl (fun _ ha => List.mem_dedup.mp ha)⟩
    exact fun _ ha i => (hv _ ha i).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · intro hf
    exact ⟨hv,fun _ hs _ g => (g.embed_sub (hs.trans hg) hf).2.2.1.trans h.length⟩

theorem framed (h : StoredRoute Z F f B L) (hF : Framed F H L)
    (hf : Active H f) (hp : PriceBound f L) (hx : (read f F.start.stock).natAbs ≤ B) :
    Framed Z (wall H f) (frameSize d L B) := by
  refine ⟨h.used.enlarge (by unfold frameSize;omega),h.space _ hF.space,?_,?_⟩
  · obtain ⟨A,hA,he⟩ := wall_generators H f L L hF.small hf hp
    exact ⟨A,fun a ha i => (hA a ha i).trans (by unfold frameSize;omega),he⟩
  · obtain ⟨r,hr,he⟩ := hF.level
    obtain ⟨T,ht,hs⟩ := new_levels H f L L hF.small hf hp
    rw [h.refines.first]
    refine ⟨T r (read f F.start.stock),fun i => (hs _ _ _ _ hr hx i).trans ?_,
      (ht _ _ _).mpr ⟨he,price_mark _ _⟩⟩
    exact_mod_cast (show representativeSize d L L L B ≤ frameSize d L B from Nat.le_add_left ..)

end StoredRoute

theorem frame_store : FrameStore := by
  intro d F f L B h hb
  obtain ⟨Z,hz⟩ := StoredRoute.make h hb
  exact ⟨Z,hz,fun _ hF hf hp => hz.framed hF hf hp hb.start⟩

end VASS.Ordinary.Raw.Terminal
