import Proofs.Upper.MixedProjection.Geometry
import Proofs.Upper.StoredChunk.Alphabet
import Proofs.Upper.StoredChunk.Project
import Proofs.Upper.RouteOffsets.Theorem

/-! Keep the route bridges and all possible return walks. A walk with
maximal edge support witnesses that any two paths from the starting
control to the same point differ by an element of the cycle space.
No enabling claim is made for that witness. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Store Exchange

variable {d L M V N B p q r k n s h T : ℕ} {G K Q w u v l g : List (Arc d)}
    {W F D : Finset (Fin d)} {H : Space d} {x y z : Config d}
    {A C : Chunk d} {i j : Fin d} {f : ℕ → ℕ}
    {a b P : ℕ} {Y : Site d} {t : List (Site d)} {β : Stock d}

namespace Private

theorem covered_route (hw : Walk G p w q) :
    ∃ K, RouteSupport G p w K ∧ Covered K p := by
  classical
  let F := G.toFinset.powerset.filter (fun s => ∃ u, Walk G p u q ∧ w ⊆ u ∧ u.toFinset = s)
  have mem {u} (hu : Walk G p u q) (hs : w ⊆ u) : u.toFinset ∈ F := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_,u,hu,hs,rfl⟩
    exact fun a ha => List.mem_toFinset.mpr (hu.subset (List.mem_toFinset.mp ha))
  obtain ⟨s,hs,hmax⟩ := F.exists_max_image Finset.card ⟨_,mem hw (List.Subset.refl _)⟩
  obtain ⟨v,hv,hsub,rfl⟩ := (Finset.mem_filter.mp hs).2
  let K := G.filter (fun a => a ∈ v)
  have hg : K ⊆ G := fun _ h => (List.mem_filter.mp h).1
  have hv' : v ⊆ K := fun _ h => List.mem_filter.mpr ⟨hv.subset h,decide_eq_true h⟩
  have hc : K ⊆ v := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  refine ⟨K,⟨hg,List.length_filter_le ..,hsub.trans hv',?_⟩,v,q,Exchange.restrict_walk hv hv',hc⟩
  rintro a b i rfl ha g hloop
  obtain ⟨j,ha',hb⟩ := hw.cut
  obtain rfl := Line.finish_unique ha ha'
  have hi : i ∈ v.map Arc.src ++ [q] := by
    rcases List.mem_append.mp hb.start with h|h
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      exact List.mem_append_left _ (List.mem_map_of_mem (hsub (List.mem_append_right _ he)))
    exact List.mem_append_right _ h
  obtain ⟨l,m,rfl,hl,hm⟩ := hv.endpoint hi
  have h : l++m ⊆ l++g++m := by simp [List.subset_def]; grind
  have h' := hmax _ (mem ((hl.append hloop).append hm) (hsub.trans h))
  have he : (l++m).toFinset = (l++g++m).toFinset :=
    Finset.eq_of_subset_of_card_le (fun _ e => List.mem_toFinset.mpr (h (List.mem_toFinset.mp e))) h'
  apply List.Subset.trans _ hv'
  intro e he'
  rw [← List.mem_toFinset,he]
  simp [he']

end Private
end VASS.Ordinary.Raw.Terminal.Outer
