import Proofs.Upper.GuardMap.Step

namespace VASS.Ordinary.Raw.GuardMap

variable {d p q r k b L M N B R : ℕ} {G H W w u v : List (Arc d)}
    {x y z X Y Z : Config d} {i j l : Fin d} {a e : Arc d} {s : Stocking d}
    {J K : Journey d} {f : GuardMap d}

theorem forward (hf : f.Sound G) (hs : f.Tight s) (hx : f.Ties s x X)
    (hw : Run G x w y) :
    ∃ Y, Run (G.map f.edge) X (w.map f.edge) Y ∧ f.Ties s y Y := by
  induction hw generalizing X with
  | nil => exact ⟨_,.nil _,hx⟩
  | cons ha he _ ih =>
    obtain ⟨Y,hY,hy⟩ := forward_step hf hs hx ha he
    obtain ⟨Z,hZ,hz⟩ := ih hy
    exact ⟨_,.cons (List.mem_map_of_mem ha) hY hZ,hz⟩

theorem backward (hf : f.Sound G) (hx : f.Ties s x X) (hy : f.Ties s y Y)
    (hw : Run (G.map f.edge) X u Y) :
    ∃ w, Run G x w y ∧ w.map f.edge = u := by
  induction hw generalizing x with
  | nil =>
    have e := hx.unique hy hf
    subst y
    exact ⟨_,.nil _,rfl⟩
  | cons ha he _ ih =>
    obtain ⟨a,ha',rfl⟩ := List.mem_map.mp ha
    obtain ⟨z,hz,hZ⟩ := backward_step hf hx ha' he
    obtain ⟨w,hw,rfl⟩ := ih hZ hy
    exact ⟨_,.cons ha' hz hw,rfl⟩

theorem simulates : Simulates := by
  intro d G f s x X hf hx
  exact ⟨fun hs _ _ h => forward hf hs hx h,fun _ _ _ hw hy => backward hf hx hy hw⟩

end VASS.Ordinary.Raw.GuardMap
