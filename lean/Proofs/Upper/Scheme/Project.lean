import Proofs.Upper.Scheme.Basic

namespace VASS.Ordinary.Raw

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c : List (Arc d)}

open Store

theorem Scheme.forget (h : Scheme (product G f Q) x y m) :
    Scheme G (Store.forget Q x) (Store.forget Q y) m := by
  induction h with
  | @power x y u c v b n hs hw =>
    obtain ⟨hl,r,hu,hc,hv⟩ := hs
    have hh := List.Subset.refl (product G f Q)
    have hg : Run G (Store.forget Q x)
        ((u ++ copies c n ++ v).map (project Q)) (Store.forget Q y) :=
      hw.map _ _ (fun _ ha => (edge_facts ha).1)
        (fun _ _ _ _ hf => ⟨congrArg (control Q) hf.1,congrArg (control Q) hf.2.1,hf.2.2⟩)
    rw [List.map_append,List.map_append,Travel.copies_map] at hg
    refine .power ⟨?_,_,project_walk hh hu,project_walk hh hc,project_walk hh hv⟩ hg
    simpa only [List.length_map] using hl
  | join _ _ ih jh => exact ih.join jh

theorem Flat.project (h : Flat (product G f Q) (liftConfig f Q x) (liftConfig f Q y) B)
    (hx : (Linear.read f x.stock).natAbs ≤ Q) (hy : (Linear.read f y.stock).natAbs ≤ Q) :
    Flat G x y B := by
  obtain ⟨m,hl,hs⟩ := h
  have hp := hs.forget
  rw [forget_lift hx,forget_lift hy] at hp
  exact ⟨_,hl,hp⟩

end VASS.Ordinary.Raw
