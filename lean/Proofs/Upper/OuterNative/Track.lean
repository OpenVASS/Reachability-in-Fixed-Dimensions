import Statements.OuterNative
import Proofs.Upper.MiddleList.Theorem
import Proofs.Upper.SplitVisit.Theorem

/-! Count the route using the original graph length. The bound on
updates and the ambient size of the interval can be larger. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Linear Linear.Ordered Linear.Grouping Chain

variable {d L P U K n m r q l M R E X Y : ℕ} {F Z : Journey d}
  {G w : List (Arc d)} {x y z : Config d} {H : Space d} {J : Finset (Fin d)}
  {A : Middle d} {s t : Chain d} {T : Track d l} {I : Panel d l q}
  {f : Fin l → Row d} {a : Fin l → Fin q → ℕ}

theorem native_track (hc : CoreData F A H L) (hp : F.graph.length ≤ P)
    (he : cycleSpace A.core.graph = H) :
    ∃ l, ∃ T : Track d l, l ≤ P+1 ∧ l ≤ L+1 ∧
      T.Realizes F.graph A.first A.middle A.last H L := by
  obtain ⟨js,bs,hr⟩ := component_split _ _ _ _ hc.used.run
  obtain ⟨l,T,ht⟩ := Track.index hr.itinerary hr.bridges
  have hj := ht.enum
  subst js
  have hs (i : Fin l) := hr.slots _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have hm : A.core.graph.length ≤ P :=
    (clamp_length (List.nodup_dedup _) hc.sub).trans hp
  have hc' := hr.count
  have hpos := hr.length
  rw [List.length_ofFn] at hc' hpos
  refine ⟨l,T,hc'.trans (Nat.succ_le_succ hm),hc'.trans (Nat.succ_le_succ hc.used.length),
    by omega,⟨bs,hr.itinerary,hr.bridges.trans hc.sub⟩,ht.first,ht.last,ht.start,
    fun i => (hs i).run,fun i => (hs i).strong,fun i => (hs i).sub.trans hc.sub,
    fun i => (hs i).length_le.trans hc.used.length,
    fun i _ ha => hc.used.updates _ ((hs i).sub ha),fun i => (ht.cross i).mono hc.sub,
    ht.short,(entire_span hr (fun _ h => List.mem_dedup.mp h)).trans he⟩

end VASS.Ordinary.Raw.Terminal.Outer
