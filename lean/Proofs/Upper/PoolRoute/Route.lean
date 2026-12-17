import Proofs.Upper.PoolRoute.Place
import Proofs.Upper.Components.Split
import Proofs.Upper.SplitVisit.Support

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L V B E M U N : ℕ} {G H w u v : List (Arc d)}
    {W F : Finset (Fin d)} {J : Journey d} {x y z : Config d} {i : Fin d}
    {f : ℕ → ℕ} {a : Arc d} {t s : List (Site d)} {Y : Site d}

namespace Placement

theorem route {js : List (Journey d)} {bs : List (Arc d)} (h : Itinerary js bs x w y)
    (hs : ∀ J ∈ js, StoredVisit G F f J B) (hp : ∀ a ∈ bs, Travel.relabel f a ∈ G)
    (hf : F ⊆ W) (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hm : L ≤ M) (he : visitCap d B L ≤ M) (hu : Below W (marking x) w U) :
    ∃ t, Placement G W F M (project f x) (w.map (Travel.relabel f)) (project f y) t ∧
      t.length = js.length ∧
      Matched (w.map (Travel.relabel f)) (js.length * (residual d B L U * L + L)) t := by
  induction h with
  | last J =>
    obtain ⟨Y,hy,hc⟩ := visit (hs J List.mem_cons_self) hf hl hv hm he hu
    refine ⟨_,hy,rfl,hc.enlarge ?_⟩
    simp
  | @step J js bs a x w y ha _ ih =>
    have hJ := hs J List.mem_cons_self
    have he' := hp a List.mem_cons_self
    obtain ⟨Y,hy,hc⟩ := visit hJ hf hl hv hm he (init hu)
    have hh := next (v := w) (u := [a]) (next hu hJ.run)
      (Run.single (G := [a]) List.mem_cons_self ha)
    obtain ⟨s,hp',hl',hc'⟩ := ih (fun _ hj => hs _ (List.mem_cons_of_mem _ hj))
      (fun _ hj => hp _ (List.mem_cons_of_mem _ hj)) hh
    have hg := Matched.bridge (hv _ he')
    rw [List.map_append,List.map_cons]
    refine ⟨_,hy.append (.edge he' (fire f ha) hp'),by simp [hl'],?_⟩
    rw [List.length_cons,Nat.succ_mul,add_comm (js.length * _),add_assoc]
    exact hc.append (hg.append hc')

end Placement
end VASS.Ordinary.Raw.Terminal
