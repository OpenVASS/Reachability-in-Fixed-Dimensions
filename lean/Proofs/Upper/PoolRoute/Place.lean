import Proofs.Upper.PoolRoute.Match
import Proofs.Upper.StoredPools.Theorem
import Proofs.Upper.Committed.Size

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L V B E M U N : ℕ} {G H w u v : List (Arc d)}
    {W F : Finset (Fin d)} {J : Journey d} {x y z : Config d} {i : Fin d}
    {f : ℕ → ℕ} {a : Arc d} {t s : List (Site d)} {Y : Site d}

namespace Placement

theorem run (ht : Placement G W F L x w y t) : Run G x w y := by
  induction ht with
  | nil => exact .nil _
  | edge ha hf _ ih => exact .cons ha hf ih
  | stop _ _ _ _ _ _ _ ih => exact ih

theorem append (ht : Placement G W F L x w y t) (hs : Placement G W F L y u z s) :
    Placement G W F L x (w ++ u) z (t ++ s) := by
  induction ht with
  | nil => exact hs
  | edge ha hf _ ih => exact .edge ha hf (ih hs)
  | stop hr hg hw hh hp hm _ ih => exact .stop hr hg hw hh hp hm (ih hs)

theorem traverse (h : Run G x w y) : Placement G W F L x w y [] := by
  induction h with
  | nil => exact .nil _
  | cons ha hf _ ih => exact .edge ha hf ih

def project (f : ℕ → ℕ) (x : Config d) : Config d := ⟨f x.pc,x.stock⟩

theorem fire (f : ℕ → ℕ) (h : a.Fires x y) :
    (Travel.relabel f a).Fires (project f x) (project f y) :=
  ⟨congrArg f h.1,congrArg f h.2.1,h.2.2⟩

theorem projectRun (h : Run H x w y) (hp : ∀ a ∈ H, Travel.relabel f a ∈ G) :
    Run G (project f x) (w.map (Travel.relabel f)) (project f y) := by
  induction h with
  | nil => exact .nil _
  | cons ha hf _ ih => exact .cons (hp _ ha) (fire f hf) ih

theorem init (h : Below W (marking x) (u ++ v) U) : Below W (marking x) u U := by
  rintro a b rfl i hi
  exact h a (b++v) (List.append_assoc ..) i hi

theorem next (h : Below W (marking x) (u ++ v) U) (hu : Run G x u y) :
    Below W (marking y) v U := by
  rintro a b rfl i hi
  have ht := h (u ++ a) b (List.append_assoc ..).symm i hi
  rw [effect_append,← add_assoc] at ht
  rw [marking,hu.effect_eq]
  exact ht

theorem limit (h : Below W (marking x) w U) (hr : Run G x w y) :
    ∀ i ∈ W, (effect w i).natAbs ≤ U := by
  intro i hi
  have hs := h [] w rfl i hi
  have he := h w [] (List.append_nil _).symm i hi
  simp only [marking,effect_nil,add_zero] at hs he
  have := hr.effect_eq i
  omega

theorem visit (h : StoredVisit G F f J B) (hf : F ⊆ W) (hl : G.length ≤ L)
    (hv : BoundUpdates G L) (hm : L ≤ M) (he : visitCap d B L ≤ M)
    (hu : Below W (marking J.start) J.word U) :
    ∃ Y, Placement G W F M (project f J.start) (J.word.map (Travel.relabel f))
      (project f J.finish) [Y] ∧ Matched (J.word.map (Travel.relabel f))
        (residual d B L U * L) [Y] := by
  obtain ⟨_,v,hc,hs⟩ := stored_pools _ _ _ _ _ _ _ _ h hv (limit hu h.run)
  let Y : Site d := ⟨G,W,f J.start.pc,marking J.start,v,F⟩
  have hy : Y.Ready M :=
    ⟨hl.trans hm,fun _ ha i => (hv _ ha i).trans hm,fun _ _ => Int.natCast_nonneg _,
      .inr ⟨hf,hc.enlarge he⟩⟩
  refine ⟨Y,.stop hy (List.Subset.refl _) rfl rfl rfl rfl
    (traverse (projectRun h.run h.project)),Matched.tiny (by simp) ?_⟩
  simpa only [effect_relabel,billSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero] using hs

end Placement
end VASS.Ordinary.Raw.Terminal
