import Proofs.Upper.LicensedStops.Order

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d n k p q r l L M V h s U B E D S T N : ℕ} {G w u v : List (Arc d)}
    {x y z : Config d} {J W K F : Finset (Fin d)} {A : Chunk d} {a : Arc d}
    {t us vs : List (Site d)} {Y : Site d} {j : Check d} {e b : List (Event d)}
    {Z : MovementPlan d} {m : List (MovementPlan d)} {cs : List (Chunk d)}

theorem licensed_stops : LicensedStops := by
  intro d G A t s h U L ha ht
  rcases ht with hs | hs
  · exact ⟨hs.sites,fun _ _ _ => placed_stops _ _ _ _ _ _ _ _ _ _ ha hs⟩
  refine ⟨hs.sites,?_⟩
  intro D S T hd hh
  have hx : Run G A.start (A.word.take 0) A.start := .nil _
  have hw : Register.Stops G A.start.pc A.word A.finish.pc t (GuardedAt A T) := by
    simpa using hs.stops ha.run hx hh
  obtain ⟨_,_,_,hc⟩ := Register.code hw hd S (fun _ => ⟨0,hd⟩)
  have hr : Relaxed G A.start.pc A.finish.pc A.waiting A.opened
      (marking A.start) (marking A.finish) A.word T := by
    exact ⟨ha.run.walk,Finset.sdiff_subset,fun i hi => (ha.hits i hi).mono hh,
      fun _ _ he i hi _ => actual ha.run (S := A.waiting) (fun _ _ => rfl) _ _ he i hi,
      fun i _ _ => (ha.run.effect_eq i).le⟩
  refine ⟨_,_,hc.printed,hc.printed.transfer hr,?_,?_⟩
  · intro i
    rw [hc.printed.same,sub_self]
    exact dvd_zero _
  intro u j v he
  exact GuardedAt.project Register.original (hc.atStop u j v he)

theorem Licensed.relax (h₀ : Licensed G A L h t) (hl : L ≤ M) (ht : T ≤ h) :
    Licensed G A M T t := by
  refine ⟨fun Y hy => ?_,fun D S H hd hh => h₀.stops D S H hd (hh.trans ht)⟩
  obtain ⟨hY,hg,he⟩ := h₀.sites _ hy
  exact ⟨hY.increase hl,hg,he⟩

theorem StagedSide.licensed (ht : StagedSide G J x y cs L B N m)
    (hs : Sweep G s h U W x w y cs) : LicensedSide G J x y cs L B N h m := by
  refine ⟨ht.parts,?_,ht.count,ht.ready,ht.tests,ht.finish⟩
  intro Z hz
  obtain ⟨ha,_⟩ := hs.parts _ (ht.parts ▸ List.mem_map_of_mem hz)
  exact licensed_stops _ _ _ _ _ _ _ ha (.inl (ht.placed Z hz))

theorem LicensedSide.enlarge (ht : LicensedSide G J x y cs L B N h m) (hn : N ≤ E) :
    LicensedSide G J x y cs L B E h m := by
  have e : (N : ℝ) ≤ E := by exact_mod_cast hn
  exact ⟨ht.parts,ht.placed,ht.count,ht.ready,ht.tests.enlarge hn,fun i => (ht.finish i).trans e⟩

end VASS.Ordinary.Raw.Terminal
