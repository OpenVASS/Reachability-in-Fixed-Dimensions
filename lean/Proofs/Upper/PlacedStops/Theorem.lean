import Proofs.Upper.PlacedStops.Transfer

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d n k p q r L V h s U B E D S T : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {J W K F : Finset (Fin d)} {A : Chunk d} {a : Arc d}
  {t us vs : List (Site d)} {Y : Site d} {j : Check d} {e b : List (Event d)}
  {P : Portion d} {ps : List (Portion d)} {R : List (Arc d) → Site d → Prop}

theorem placed_stops : PlacedStops := by
  intro d G A t s h U L D S T ha hs hd hh
  obtain ⟨B,K,ps,hp,ht⟩ := hs
  have he := release_access _ _ _ _ _ (marking A.start) _ _ _ _ T hd (fun _ _ => Int.natCast_nonneg _) hp
  have hw : Register.Stops G A.start.pc (inserted D T ps) A.finish.pc t (GuardedAt A T) := by
    apply Register.Stops.along ht hp
    intro head P tail hp' u v hu Y hy hm i hi hn
    obtain ⟨hg,h₁⟩ := he.atCut head P tail hp' u v hu i hi hn
    exact ⟨hy.symm ▸ hg,(hm i).trans h₁.symm⟩
  obtain ⟨_,_,_,hc⟩ := Register.code hw hd S (fun _ => ⟨0,hd⟩)
  have hr := he.compare A.opened Finset.sdiff_subset (fun i hi => (ha.hits i hi).mono hh)
  have hz : marking A.start + effect A.word = marking A.finish :=
    funext fun i => (ha.run.effect_eq i).symm
  rw [hz] at hr
  refine ⟨_,_,hc.printed,hc.printed.transfer hr,?_,?_⟩
  · intro i
    rw [hc.printed.same]
    exact he.residue i
  intro u j v h
  exact GuardedAt.project Register.original (hc.atStop u j v h)

end VASS.Ordinary.Raw.Terminal
